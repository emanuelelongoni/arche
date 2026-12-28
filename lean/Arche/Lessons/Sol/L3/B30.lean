import Mathlib

/-!
Worked solutions of exercises 12 to 19 on the alternating group.
The points `1, ..., n` of the atoms are `0, ..., n - 1` here; permutations compose right first.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L3.B30

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

/-! ### Shared helpers -/

/-- The 3-cycle `(a b c)`. -/
def c3 {α : Type*} [DecidableEq α] (a b c : α) : Perm α := swap a b * swap b c

lemma c3_isThree {α : Type*} [DecidableEq α] [Fintype α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (c3 a b c).IsThreeCycle := by
  have h := isThreeCycle_swap_mul_swap_same hab.symm hbc hac
  rwa [swap_comm b a] at h

lemma c3_even {α : Type*} [DecidableEq α] [Fintype α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : c3 a b c ∈ alternatingGroup α :=
  (c3_isThree hab hac hbc).mem_alternatingGroup

lemma c3_apply {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : α) :
    c3 a b c w = if w = a then b else if w = b then c else if w = c then a else w := by
  simp only [c3, Perm.mul_apply, swap_apply_def]
  grind

lemma c3_conj {α : Type*} [DecidableEq α] (g : Perm α) (a b c : α) :
    g * c3 a b c * g⁻¹ = c3 (g a) (g b) (g c) := by
  simp only [c3, swap_apply_apply]
  group

lemma c3_rot {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : c3 a b c = c3 b c a := by
  ext w
  rw [c3_apply hab hac hbc, c3_apply hbc hab.symm hac.symm]
  grind

lemma c3_inv {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (c3 a b c)⁻¹ = c3 b a c := by
  apply inv_eq_of_mul_eq_one_right
  ext w
  rw [Perm.mul_apply, c3_apply hab.symm hbc hac, c3_apply hab hac hbc, Perm.one_apply]
  grind

lemma three_form {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α} (h : σ.IsThreeCycle) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = c3 a b c := by
  have h3 : σ ^ 3 = 1 := by rw [← h.orderOf]; exact pow_orderOf_eq_one σ
  have hcard := h.card_supportFinset
  obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty := Finset.card_pos.1 (by omega)
  have ha' : σ a ≠ a := mem_supportFinset_iff.1 ha
  have h3a : σ (σ (σ a)) = a := by
    have := congrArg (fun p : Perm α => p a) h3
    simpa [pow_succ, Perm.mul_apply] using this
  have hb : σ (σ a) ≠ σ a := fun e => ha' (σ.injective e)
  have hc : σ (σ a) ≠ a := by
    intro e
    rw [e] at h3a
    exact ha' h3a
  refine ⟨a, σ a, σ (σ a), ha'.symm, hc.symm, hb.symm, ?_⟩
  have hsub : ({a, σ a, σ (σ a)} : Finset α) = σ.supportFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_supportFinset_iff]
      rcases hw with rfl | rfl | rfl
      · exact ha'
      · exact hb
      · rw [h3a]; exact hc.symm
    · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair hb.symm]
      simp [ha'.symm, hc.symm]
  ext w
  rw [c3_apply ha'.symm hc.symm hb.symm]
  split_ifs with h1 h2 h4
  · rw [h1]
  · rw [h2]
  · rw [h4, h3a]
  · have : w ∉ σ.supportFinset := by
      rw [← hsub]; simp [h1, h2, h4]
    simpa [mem_supportFinset_iff] using this

/-- If `H` contains every `(a b y)` with `y` in `Ω`, it contains every 3-cycle on `Ω`. -/
lemma full_of_pair {α : Type*} [DecidableEq α] {H : Subgroup (Perm α)} {Ω : Finset α} {a b : α}
    (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b)
    (h : ∀ y ∈ Ω, y ≠ a → y ≠ b → c3 a b y ∈ H) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ H := by
  have h' : ∀ y ∈ Ω, y ≠ a → y ≠ b → c3 b a y ∈ H := by
    intro y hy h1 h2
    rw [← c3_inv hab h1.symm h2.symm]
    exact inv_mem (h y hy h1 h2)
  have hB : ∀ y ∈ Ω, ∀ z ∈ Ω, y ≠ z → y ≠ a → y ≠ b → z ≠ a → z ≠ b → c3 b y z ∈ H := by
    intro y hy z hz hyz h1 h2 h3 h4
    have g := h y hy h1 h2
    have m := mul_mem (mul_mem g (h z hz h3 h4)) (inv_mem g)
    rw [c3_conj] at m
    have e1 : c3 a b y a = b := by rw [c3_apply hab h1.symm h2.symm]; simp
    have e2 : c3 a b y b = y := by rw [c3_apply hab h1.symm h2.symm]; simp [hab.symm]
    have e3 : c3 a b y z = z := by
      rw [c3_apply hab h1.symm h2.symm]; simp [h3, h4, hyz.symm]
    rwa [e1, e2, e3] at m
  have hA : ∀ y ∈ Ω, ∀ z ∈ Ω, y ≠ z → y ≠ a → y ≠ b → z ≠ a → z ≠ b → c3 a y z ∈ H := by
    intro y hy z hz hyz h1 h2 h3 h4
    have g := h' y hy h1 h2
    have m := mul_mem (mul_mem g (h' z hz h3 h4)) (inv_mem g)
    rw [c3_conj] at m
    have e1 : c3 b a y b = a := by rw [c3_apply hab.symm h2.symm h1.symm]; simp
    have e2 : c3 b a y a = y := by rw [c3_apply hab.symm h2.symm h1.symm]; simp [hab]
    have e3 : c3 b a y z = z := by
      rw [c3_apply hab.symm h2.symm h1.symm]; simp [h3, h4, hyz.symm]
    rwa [e1, e2, e3] at m
  have hO : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, x ≠ y → x ≠ z → y ≠ z →
      x ≠ a → x ≠ b → y ≠ a → y ≠ b → z ≠ a → z ≠ b → c3 x y z ∈ H := by
    intro x hx y hy z hz hxy hxz hyz xa xb ya yb za zb
    have g := inv_mem (h x hx xa xb)
    rw [c3_inv hab xa.symm xb.symm] at g
    have m := mul_mem (mul_mem g (hA y hy z hz hyz ya yb za zb)) (inv_mem g)
    rw [c3_conj] at m
    have e1 : c3 b a x a = x := by rw [c3_apply hab.symm xb.symm xa.symm]; simp [hab]
    have e2 : c3 b a x y = y := by
      rw [c3_apply hab.symm xb.symm xa.symm]; simp [ya, yb, hxy.symm]
    have e3 : c3 b a x z = z := by
      rw [c3_apply hab.symm xb.symm xa.symm]; simp [za, zb, hxz.symm]
    rwa [e1, e2, e3] at m
  -- the cases where the first entry is `a` or `b`
  have first : ∀ y ∈ Ω, ∀ z ∈ Ω, y ≠ z → y ≠ a → z ≠ a → c3 a y z ∈ H := by
    intro y hy z hz hyz ya za
    by_cases yb : y = b
    · subst yb; exact h z hz za hyz.symm
    by_cases zb : z = b
    · subst zb
      rw [c3_rot ya.symm za.symm hyz, c3_rot hyz ya za]
      exact h' y hy ya yb
    exact hA y hy z hz hyz ya yb za zb
  have second : ∀ y ∈ Ω, ∀ z ∈ Ω, y ≠ z → y ≠ b → z ≠ b → c3 b y z ∈ H := by
    intro y hy z hz hyz yb zb
    by_cases ya : y = a
    · subst ya; exact h' z hz hyz.symm zb
    by_cases za : z = a
    · subst za
      rw [c3_rot yb.symm zb.symm hyz, c3_rot hyz yb zb]
      exact h y hy ya yb
    exact hB y hy z hz hyz ya yb za zb
  intro x hx y hy z hz hxy hxz hyz
  by_cases xa : x = a
  · subst xa; exact first y hy z hz hyz hxy.symm hxz.symm
  by_cases xb : x = b
  · subst xb; exact second y hy z hz hyz hxy.symm hxz.symm
  by_cases ya : y = a
  · subst ya
    rw [c3_rot hxy hxz hyz]; exact first z hz x hx hxz.symm hyz.symm hxy
  by_cases yb : y = b
  · subst yb
    rw [c3_rot hxy hxz hyz]; exact second z hz x hx hxz.symm hyz.symm hxy
  by_cases za : z = a
  · subst za
    rw [c3_rot hxy hxz hyz, c3_rot hyz hxy.symm hxz.symm]
    exact first x hx y hy hxy hxz hyz
  by_cases zb : z = b
  · subst zb
    rw [c3_rot hxy hxz hyz, c3_rot hyz hxy.symm hxz.symm]
    exact second x hx y hy hxy hxz hyz
  exact hO x hx y hy z hz hxy hxz hyz xa xb ya yb za zb

lemma alt_le_of_all {α : Type*} [DecidableEq α] [Fintype α] {H : Subgroup (Perm α)}
    (h : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ H) : alternatingGroup α ≤ H := by
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro σ hσ
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := three_form hσ
  exact h a b c h1 h2 h3

/-- In a finite alternating group there is no subgroup of index 2. -/
lemma no_index_two {α : Type*} [DecidableEq α] [Fintype α] (H : Subgroup (alternatingGroup α))
    (h : H.index = 2) : False := by
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, closure_le]
    intro σ hσ
    have h3 : σ ^ 3 = 1 := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← (show (σ : Perm α).IsThreeCycle from hσ).orderOf,
        pow_orderOf_eq_one]
      rfl
    have h4 : (σ ^ 2) ^ 2 = σ := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
    rw [← h4]
    exact sq_mem_of_index_two h (σ ^ 2)
  rw [htop, index_top] at h
  omega

/-! ### Exercise 12 -/

/-- `x.grp.permutations.alternating-group.12.solution` -/
theorem ex12 :
    (∀ n : ℕ, (∀ a b : alternatingGroup (Fin n), a * b = b * a) ↔ n ≤ 3) ∧
    (∀ n : ℕ, 4 ≤ n → Subgroup.center (alternatingGroup (Fin n)) = ⊥) ∧
    alternatingGroup (Fin 1) = ⊥ ∧ alternatingGroup (Fin 2) = ⊥ ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    alternatingGroup (Fin 3) = zpowers (c3 0 1 2) ∧
    c3 (0 : Fin 4) 1 2 * c3 0 1 3 = swap 0 2 * swap 1 3 ∧
    c3 (0 : Fin 4) 1 3 * c3 0 1 2 = swap 0 3 * swap 1 2 := by
  have hc : ∀ n : ℕ, 4 ≤ n → Subgroup.center (alternatingGroup (Fin n)) = ⊥ := fun n hn =>
    alternatingGroup.center_eq_bot (by simpa using hn)
  have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, hc, ?_, ?_, h3, ?_, by decide, by decide⟩
  · intro n
    constructor
    · intro hcomm
      by_contra hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have htop : Subgroup.center (alternatingGroup (Fin (m + 3))) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        rw [mem_center_iff]
        intro h
        exact hcomm h g
      rw [hc (m + 3) (by omega)] at htop
      exact bot_ne_top htop
    · intro hn
      interval_cases n <;> decide
  · exact eq_bot_of_card_eq _ (by rw [Nat.card_eq_fintype_card]; decide)
  · exact eq_bot_of_card_eq _ (by rw [Nat.card_eq_fintype_card]; decide)
  · symm
    apply eq_of_le_of_card_ge
    · rw [zpowers_le]; exact c3_even (by decide) (by decide) (by decide)
    · rw [h3, Nat.card_zpowers,
        (c3_isThree (α := Fin 3) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
          (by decide)).orderOf]

/-! ### Exercise 13 -/

/-- The elements of the Klein group on four points. -/
def Vset : Finset (Perm (Fin 4)) := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- The Klein group `V`. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {g | g ∈ Vset}
  one_mem' := show (1 : Perm (Fin 4)) ∈ Vset by decide
  mul_mem' := by
    have : ∀ a ∈ Vset, ∀ b ∈ Vset, a * b ∈ Vset := by decide
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ Vset, a⁻¹ ∈ Vset := by decide
    exact fun {a} ha => this a ha

instance : DecidablePred (· ∈ V) := fun g => inferInstanceAs (Decidable (g ∈ Vset))

lemma V_le : V ≤ alternatingGroup (Fin 4) := by
  intro g hg
  have : ∀ a ∈ Vset, sign a = 1 := by decide
  exact mem_alternatingGroup.2 (this g hg)

lemma V_card : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `x.grp.permutations.alternating-group.13.solution` -/
theorem ex13 :
    -- (a)
    (∀ n : ℕ, 5 ≤ n → ∀ σ : alternatingGroup (Fin n), (σ : Perm (Fin n)).IsThreeCycle →
      ∃ x y : alternatingGroup (Fin n), ⁅x, y⁆ = σ) ∧
    -- (b) V is normal
    (∀ g v : Perm (Fin 4), v ∈ V → g * v * g⁻¹ ∈ V) ∧ V ≤ alternatingGroup (Fin 4) ∧
    (∀ g : Perm (Fin 4), g ∈ V ↔ g = 1 ∨ (g * g = 1 ∧ ∀ i, g i ≠ i)) ∧
    (∀ g ∈ V, g * g = 1) ∧
    (∀ a ∈ V, ∀ b ∈ V, a ≠ 1 → b ≠ 1 → a ≠ b → a * b ∈ V ∧ a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) ∧
    -- quotient of order 3
    Nat.card V = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    V.relIndex (alternatingGroup (Fin 4)) = 3 ∧
    (∀ x ∈ alternatingGroup (Fin 4), ∀ y ∈ alternatingGroup (Fin 4), ⁅x, y⁆ ∈ V) ∧
    -- every non-identity element of V is a commutator, and the commutators generate V
    (∀ v ∈ V, v ≠ 1 → ∃ x ∈ alternatingGroup (Fin 4), ∃ y ∈ alternatingGroup (Fin 4), ⁅x, y⁆ = v) ∧
    ⁅c3 (0 : Fin 4) 1 2, c3 (0 : Fin 4) 1 3⁆ = swap 0 1 * swap 2 3 ∧
    closure {g : Perm (Fin 4) | ∃ x ∈ alternatingGroup (Fin 4), ∃ y ∈ alternatingGroup (Fin 4),
      ⁅x, y⁆ = g} = V ∧
    c3 (0 : Fin 4) 1 2 * (swap 0 1 * swap 2 3) * (c3 (0 : Fin 4) 1 2)⁻¹ = swap 0 3 * swap 1 2 ∧
    c3 (0 : Fin 4) 2 1 * (swap 0 1 * swap 2 3) * (c3 (0 : Fin 4) 2 1)⁻¹ = swap 0 2 * swap 1 3 ∧
    -- (c)
    (∀ σ : Perm (Fin 4), σ.IsThreeCycle → σ ∉ V ∧
      ¬ ∃ x ∈ alternatingGroup (Fin 4), ∃ y ∈ alternatingGroup (Fin 4), ⁅x, y⁆ = σ) := by
  have hcomm : ∀ x ∈ alternatingGroup (Fin 4), ∀ y ∈ alternatingGroup (Fin 4), ⁅x, y⁆ ∈ V := by
    simp only [mem_alternatingGroup]; decide
  have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hgen : ∀ v ∈ V, v ≠ 1 →
      ∃ x ∈ alternatingGroup (Fin 4), ∃ y ∈ alternatingGroup (Fin 4), ⁅x, y⁆ = v := by
    simp only [mem_alternatingGroup]; decide
  refine ⟨?_, by decide, V_le, by decide, by decide, by decide, V_card, hA4, ?_, hcomm, hgen,
    by decide, ?_, by decide, by decide, ?_⟩
  · intro n hn σ hσ
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := three_form hσ
    have h2 : 1 < ({a, b, c}ᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_three (a := a) (b := b) (c := c)
      omega
    obtain ⟨d, hd, f, hf, hdf⟩ := Finset.one_lt_card.1 h2
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hd hf
    obtain ⟨da, db, dc⟩ := hd
    obtain ⟨fa, fb, fc⟩ := hf
    have hx : swap a b * swap d f ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup, Perm.sign_mul, sign_swap hab, sign_swap hdf]; decide
    have hy : swap a c * swap d f ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup, Perm.sign_mul, sign_swap hac, sign_swap hdf]; decide
    refine ⟨⟨_, hx⟩, ⟨_, hy⟩, Subtype.ext ?_⟩
    change ⁅swap a b * swap d f, swap a c * swap d f⁆ = (σ : Perm (Fin n))
    have d1 : Commute (swap d f) (swap a b) :=
      (Perm.disjoint_swap_swap (by simp [da, db, fa, fb, hab, hdf])).commute
    have d2 : Commute (swap d f) (swap a c) :=
      (Perm.disjoint_swap_swap (by simp [da, dc, fa, fc, hac, hdf])).commute
    have sq : swap d f * swap d f = 1 := swap_mul_self d f
    have ix : (swap a b * swap d f)⁻¹ = swap a b * swap d f := by
      rw [mul_inv_rev, swap_inv, swap_inv, d1.eq]
    have iy : (swap a c * swap d f)⁻¹ = swap a c * swap d f := by
      rw [mul_inv_rev, swap_inv, swap_inv, d2.eq]
    have xy : swap a b * swap d f * (swap a c * swap d f) = swap a b * swap a c := by
      rw [d2.eq.symm, mul_assoc, ← mul_assoc (swap d f), sq, one_mul]
    rw [commutatorElement_def, ix, iy, mul_assoc (_ * _ * _), xy, e]
    have acb : swap a b * swap a c = c3 a c b := by
      rw [c3, swap_comm c b]
      have := c3_rot (a := b) (b := a) (c := c) hab.symm hbc hac
      simp only [c3] at this
      rw [swap_comm b a] at this
      rw [this]
      ext w
      simp only [Perm.mul_apply, swap_apply_def]
      grind
    rw [acb]
    ext w
    simp only [Perm.mul_apply, c3_apply hac hab hbc.symm, c3_apply hab hac hbc]
    grind
  · have h := (V.subgroupOf (alternatingGroup (Fin 4))).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe V_le).toEquiv, V_card, hA4] at h
    change (V.subgroupOf (alternatingGroup (Fin 4))).index = 3
    omega
  · apply le_antisymm
    · rw [closure_le]
      rintro g ⟨x, hx, y, hy, rfl⟩
      exact hcomm x hx y hy
    · intro v hv
      by_cases h1 : v = 1
      · rw [h1]; exact one_mem _
      · exact subset_closure (hgen v hv h1)
  · intro σ hσ
    have hn : σ ∉ V := by
      intro hV
      have h2 : σ * σ = 1 := by
        have : ∀ g ∈ V, g * g = 1 := by decide
        exact this σ hV
      have h3 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, h2])
      rw [hσ.orderOf] at h3
      omega
    refine ⟨hn, ?_⟩
    rintro ⟨x, hx, y, hy, rfl⟩
    exact hn (hcomm x hx y hy)

/-! ### Exercise 14 -/

/-- `ℤˣ` acting on two points. -/
def flip2 : ℤˣ →* Perm (Fin 2) where
  toFun u := if u = 1 then 1 else swap 0 1
  map_one' := by simp
  map_mul' := by decide

/-- The embedding of `S_n` into `S_{n+2}` of the example. -/
def emb (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 2)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp
    ((sumCongrHom (Fin n) (Fin 2)).comp ((MonoidHom.id _).prod (flip2.comp sign)))

lemma emb_even (n : ℕ) (σ : Perm (Fin n)) : emb n σ ∈ alternatingGroup (Fin (n + 2)) := by
  rw [mem_alternatingGroup]
  change sign (finSumFinEquiv.permCongr (Perm.sumCongr σ (flip2 (sign σ)))) = 1
  rw [sign_permCongr, sign_sumCongr]
  have : ∀ u : ℤˣ, u * sign (flip2 u) = 1 := by decide
  exact this _

def embA (n : ℕ) : Perm (Fin n) →* alternatingGroup (Fin (n + 2)) :=
  (emb n).codRestrict _ (emb_even n)

lemma embA_inj (n : ℕ) : Function.Injective (embA n) := by
  intro a b h
  have h' : finSumFinEquiv.permCongr (Perm.sumCongr a (flip2 (sign a)))
      = finSumFinEquiv.permCongr (Perm.sumCongr b (flip2 (sign b))) := congrArg Subtype.val h
  have h'' := finSumFinEquiv.permCongr.injective h'
  ext1 i
  have := congrArg (fun p : Perm (Fin n ⊕ Fin 2) => p (Sum.inl i)) h''
  simpa using this

lemma no_emb {G : Type*} [Group G] {m : ℕ} {f : G →* alternatingGroup (Fin m)}
    (hf : Function.Injective f) : Nat.card G ∣ Nat.card (alternatingGroup (Fin m)) :=
  card_dvd_of_injective f hf

lemma altcard (m : ℕ) (hm : m ≤ 5) : Nat.card (alternatingGroup (Fin m)) =
    if m ≤ 2 then 1 else if m = 3 then 3 else if m = 4 then 12 else 60 := by
  rw [Nat.card_eq_fintype_card]
  interval_cases m <;> decide

lemma order4_small (m : ℕ) (hm : m ≤ 5) (g : Perm (Fin m)) (hg : orderOf g = 4) :
    g.IsCycle ∧ g.supportFinset.card = 4 ∧ sign g = -1 := by
  have h1 : (g.cycleType).lcm = 4 := by rw [lcm_cycleType, hg]
  have hsum : g.cycleType.sum ≤ 5 := by
    rw [sum_cycleType]
    exact le_trans (Finset.card_le_univ _) (by simpa using hm)
  have h4 : 4 ∈ g.cycleType := by
    by_contra h
    have : g.cycleType.lcm ∣ 2 := by
      rw [Multiset.lcm_dvd]
      intro a ha
      have ha4 : a ∣ 4 := h1 ▸ Multiset.dvd_lcm ha
      have := Nat.le_of_dvd (by norm_num) ha4
      have := two_le_of_mem_cycleType ha
      have : a ≠ 4 := fun e => h (e ▸ ha)
      interval_cases a <;> omega
    rw [h1] at this
    omega
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h4
  have ht0 : t = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have : 2 ≤ a := two_le_of_mem_cycleType (σ := g) (ht ▸ Multiset.mem_cons_of_mem ha)
    have := Multiset.le_sum_of_mem ha
    rw [ht, Multiset.sum_cons] at hsum
    omega
  rw [ht0] at ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_cycleType_eq_one, ht]; rfl
  · rw [← sum_cycleType, ht]; rfl
  · rw [sign_of_cycleType, ht]; decide

/-- `x.grp.permutations.alternating-group.14.solution` -/
theorem ex14 :
    IsLeast {m | ∃ f : Perm (Fin 2) →* alternatingGroup (Fin m), Function.Injective f} 4 ∧
    IsLeast {m | ∃ f : Perm (Fin 3) →* alternatingGroup (Fin m), Function.Injective f} 5 ∧
    IsLeast {m | ∃ f : Multiplicative (ZMod 4) →* alternatingGroup (Fin m),
      Function.Injective f} 6 ∧
    IsLeast {m | ∃ f : Perm (Fin 4) →* alternatingGroup (Fin m), Function.Injective f} 6 ∧
    -- the subgroups given
    (swap (0 : Fin 4) 1 * swap 2 3 ∈ alternatingGroup (Fin 4) ∧
      orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 ∧
      (emb 2).range = zpowers (swap (0 : Fin 4) 1 * swap 2 3)) ∧
    (∀ n : ℕ, ∃ f : Perm (Fin n) →* alternatingGroup (Fin (n + 2)), Function.Injective f ∧
      ∀ σ, (f σ : Perm (Fin (n + 2))) = finSumFinEquiv.permCongr
        (Perm.sumCongr σ (if sign σ = 1 then 1 else swap 0 1))) ∧
    (c3 (0 : Fin 6) 1 2 * swap 2 3 * swap 4 5 ∈ alternatingGroup (Fin 6) ∧
      orderOf (c3 (0 : Fin 6) 1 2 * swap 2 3 * swap 4 5) = 4) ∧
    -- elements of order 4 in small degrees
    (∀ m ≤ 5, ∀ g : Perm (Fin m), orderOf g = 4 →
      g.IsCycle ∧ g.supportFinset.card = 4 ∧ sign g = -1) := by
  have hg2 : orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hg4 : orderOf (c3 (0 : Fin 6) 1 2 * swap 2 3 * swap 4 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hg4e : c3 (0 : Fin 6) 1 2 * swap 2 3 * swap 4 5 ∈ alternatingGroup (Fin 6) := by
    rw [mem_alternatingGroup]; decide
  have c2 : Nat.card (Perm (Fin 2)) = 2 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have c3' : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have c4' : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨⟨⟨embA 2, embA_inj 2⟩, ?_⟩, ⟨⟨embA 3, embA_inj 3⟩, ?_⟩, ⟨?_, ?_⟩,
    ⟨⟨embA 4, embA_inj 4⟩, ?_⟩, ⟨?_, hg2, ?_⟩, ?_, ⟨hg4e, hg4⟩, order4_small⟩
  · rintro m ⟨f, hf⟩
    by_contra h
    have := no_emb hf
    rw [c2, altcard m (by omega)] at this
    interval_cases m <;> norm_num at this
  · rintro m ⟨f, hf⟩
    by_contra h
    have hd := no_emb hf
    rw [c3', altcard m (by omega)] at hd
    have hm : m = 4 := by interval_cases m <;> first | rfl | (norm_num at hd)
    subst hm
    apply no_index_two f.range
    have h1 := f.range.card_mul_index
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, c3', altcard 4 (by omega)] at h1
    norm_num at h1
    omega
  · let g : alternatingGroup (Fin 6) := ⟨_, hg4e⟩
    have ho : orderOf g = 4 := by rw [orderOf_mk, hg4]
    have e : Multiplicative (ZMod 4) ≃* zpowers g := by
      apply mulEquivOfCyclicCardEq
      rw [Nat.card_zpowers, ho]
      simp
    exact ⟨(zpowers g).subtype.comp e.toMonoidHom,
      (zpowers g).subtype_injective.comp e.injective⟩
  · rintro m ⟨f, hf⟩
    by_contra h
    have hm : m ≤ 5 := by omega
    have ho : orderOf (f (Multiplicative.ofAdd 1) : Perm (Fin m)) = 4 := by
      rw [orderOf_coe, orderOf_injective f hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have h1 := (order4_small m hm _ ho).2.2
    have h2 : sign (f (Multiplicative.ofAdd 1) : Perm (Fin m)) = 1 :=
      mem_alternatingGroup.1 (f _).2
    rw [h2] at h1
    exact absurd h1 (by decide)
  · rintro m ⟨f, hf⟩
    by_contra h
    have := no_emb hf
    rw [c4', altcard m (by omega)] at this
    interval_cases m <;> norm_num at this
  · rw [mem_alternatingGroup]; decide
  · apply le_antisymm
    · rintro x ⟨σ, rfl⟩
      have : ∀ σ : Perm (Fin 2), σ = 1 ∨ σ = swap 0 1 := by decide
      rcases this σ with rfl | rfl
      · rw [map_one]; exact one_mem _
      · have : emb 2 (swap 0 1) = swap (0 : Fin 4) 1 * swap 2 3 := by decide
        rw [this]; exact mem_zpowers _
    · rw [zpowers_le]
      exact ⟨swap 0 1, by decide⟩
  · intro n
    exact ⟨embA n, embA_inj n, fun σ => rfl⟩

/-! ### Exercise 15 -/

/-- Rotation by `k` steps of the `n`-gon. -/
def rot {n : ℕ} [NeZero n] (k : Fin n) : Perm (Fin n) := Equiv.addRight k

/-- The reflection `i ↦ k - i` of the `n`-gon. -/
def refl {n : ℕ} [NeZero n] (k : Fin n) : Perm (Fin n) := Equiv.subLeft k

lemma rot_apply {n : ℕ} [NeZero n] (k i : Fin n) : rot k i = i + k := rfl
lemma refl_apply {n : ℕ} [NeZero n] (k i : Fin n) : refl k i = k - i := rfl

/-- The symmetry group of the regular `n`-gon. -/
def Dgon (n : ℕ) [NeZero n] : Subgroup (Perm (Fin n)) where
  carrier := {g | (∃ k, g = rot k) ∨ ∃ k, g = refl k}
  one_mem' := Or.inl ⟨0, by ext i; simp [rot_apply]⟩
  mul_mem' := by
    rintro a b (⟨k, rfl⟩ | ⟨k, rfl⟩) (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨l + k, by ext i; simp [rot_apply, Perm.mul_apply, add_assoc]⟩
    · exact Or.inr ⟨l + k, by
        ext i; simp only [Perm.mul_apply, rot_apply, refl_apply]; congr 1; abel⟩
    · exact Or.inr ⟨k - l, by
        ext i; simp only [Perm.mul_apply, rot_apply, refl_apply]; congr 1; abel⟩
    · exact Or.inl ⟨k - l, by
        ext i; simp only [Perm.mul_apply, rot_apply, refl_apply]; congr 1; abel⟩
  inv_mem' := by
    rintro a (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine Or.inl ⟨-k, inv_eq_of_mul_eq_one_right ?_⟩
      ext i; simp [rot_apply, Perm.mul_apply]
    · refine Or.inr ⟨k, inv_eq_of_mul_eq_one_right ?_⟩
      ext i; simp [refl_apply, Perm.mul_apply]

lemma rot_one (m : ℕ) : rot (n := m + 1) 1 = finRotate (m + 1) := by
  ext1 i
  rw [rot_apply, finRotate_apply]

open Fin.NatCast in
lemma rot_eq_pow (m : ℕ) (k : Fin (m + 1)) : rot k = finRotate (m + 1) ^ k.val := by
  have h : ∀ (j : ℕ) (i : Fin (m + 1)), (finRotate (m + 1) ^ j) i = i + (j : Fin (m + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]
  ext1 i
  rw [h, Fin.cast_val_eq_self, rot_apply]

lemma sign_rot (n : ℕ) [NeZero n] (k : Fin n) : sign (rot k) = (-1) ^ ((n - 1) * k.val) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  rw [rot_eq_pow, map_pow, sign_finRotate, ← pow_mul]

lemma sign_refl (n : ℕ) [NeZero n] (k : Fin n) (f : ℕ)
    (hf : (Finset.univ.filter (fun i : Fin n => k - i = i)).card = f) :
    sign (refl k) = (-1) ^ ((n - f) / 2) := by
  have h2 : refl k ^ 2 = 1 := by
    ext1 i; simp [pow_two, Perm.mul_apply, refl_apply]
  rw [sign_of_pow_two_eq_one h2, Fintype.card_fin]
  congr 3
  rw [← hf]
  exact Fintype.card_of_subtype _ (fun x => by
    simp [Function.mem_fixedPoints, Function.IsFixedPt, refl_apply])

lemma refl_iff {n : ℕ} [NeZero n] (k i : Fin n) : k - i = i ↔ i + i = k := by
  rw [sub_eq_iff_eq_add, eq_comm]

lemma fix_odd (n : ℕ) [NeZero n] (hn : n % 2 = 1) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => k - i = i)).card = 1 := by
  have inj : Function.Injective (fun i : Fin n => i + i) := by
    intro i j h
    have h' := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite] at h'
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    split_ifs at h' <;> omega
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 inj) k
  rw [Finset.card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, refl_iff]
  constructor
  · intro h; exact inj (h.trans hj.symm)
  · rintro rfl; exact hj

lemma fix_even_odd (n : ℕ) [NeZero n] (hn : n % 2 = 0) (k : Fin n) (hk : k.val % 2 = 1) :
    (Finset.univ.filter (fun i : Fin n => k - i = i)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  rw [refl_iff] at h
  have h' := congrArg Fin.val h
  simp only [Fin.val_add_eq_ite] at h'
  have := i.isLt
  split_ifs at h' <;> omega

lemma fix_even_even (n : ℕ) [NeZero n] (hn : n % 2 = 0) (k : Fin n) (hk : k.val % 2 = 0) :
    (Finset.univ.filter (fun i : Fin n => k - i = i)).card = 2 := by
  have := k.isLt
  have := NeZero.pos n
  rw [Finset.card_eq_two]
  refine ⟨⟨k.val / 2, by omega⟩, ⟨k.val / 2 + n / 2, by omega⟩, ?_, ?_⟩
  · rw [Ne, Fin.ext_iff]; change ¬ (k.val / 2 = k.val / 2 + n / 2); omega
  ext i
  have := i.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, refl_iff]
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_add_eq_ite]
  change _ ↔ i.val = k.val / 2 ∨ i.val = k.val / 2 + n / 2
  split_ifs <;> omega

lemma Dgon_mem (n : ℕ) [NeZero n] (g : Perm (Fin n)) :
    g ∈ Dgon n ↔ (∃ k, g = rot k) ∨ ∃ k, g = refl k := Iff.rfl

lemma Dgon_card (n : ℕ) [NeZero n] (hn : 3 ≤ n) : Nat.card (Dgon n) = 2 * n := by
  have v1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let F : Fin n ⊕ Fin n → Dgon n := Sum.elim (fun k => ⟨rot k, Or.inl ⟨k, rfl⟩⟩)
    (fun k => ⟨refl k, Or.inr ⟨k, rfl⟩⟩)
  have ne : ∀ k l : Fin n, rot k ≠ refl l := by
    intro k l h
    have h0 := congrArg (fun p : Perm (Fin n) => p 0) h
    have h1 := congrArg (fun p : Perm (Fin n) => p 1) h
    simp only [rot_apply, refl_apply, zero_add, sub_zero] at h0 h1
    subst h0
    have h2 : (1 : Fin n) + 1 = 0 := by
      have : (1 : Fin n) + k = k + -1 := by rw [h1, sub_eq_add_neg]
      rw [add_comm (1 : Fin n)] at this
      have := add_left_cancel this
      nth_rewrite 2 [this]
      exact add_neg_cancel _
    have h3 := congrArg Fin.val h2
    rw [Fin.val_add_eq_ite, v1, Fin.val_zero] at h3
    split_ifs at h3 <;> omega
  have bij : Function.Bijective F := by
    constructor
    · rintro (k | k) (l | l) h <;> have h' := congrArg Subtype.val h <;> simp [F] at h'
      · have := congrArg (fun p : Perm (Fin n) => p 0) h'
        simp only [rot_apply, zero_add] at this
        rw [this]
      · exact absurd h' (ne _ _)
      · exact absurd h'.symm (ne _ _)
      · have := congrArg (fun p : Perm (Fin n) => p 0) h'
        simp only [refl_apply, sub_zero] at this
        rw [this]
    · rintro ⟨g, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr k, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, two_mul]

/-- The small cases of exercise 15: `A_3` for the triangle, the Klein group for the square. -/
lemma ex15_small :
    (∀ g : Perm (Fin 3), g ∈ Dgon 3 ⊓ alternatingGroup (Fin 3) ↔ ∃ k : Fin 3, g = rot k) ∧
    Dgon 3 ⊓ alternatingGroup (Fin 3) = alternatingGroup (Fin 3) ∧
    Dgon 4 ⊓ alternatingGroup (Fin 4) = V := by
  have h3 : ∀ g : Perm (Fin 3), sign g = 1 → ∃ k : Fin 3, g = rot k := by
    unfold rot; decide
  have r3 : ∀ k : Fin 3, sign (rot k) = 1 := by unfold rot; decide
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h; exact h3 g (mem_alternatingGroup.1 h.2)
    · rintro ⟨k, rfl⟩
      exact ⟨Or.inl ⟨k, rfl⟩, mem_alternatingGroup.2 (r3 k)⟩
  · refine inf_eq_right.2 (fun g hg => ?_)
    exact Or.inl (h3 g (mem_alternatingGroup.1 hg))
  · have a : ∀ k : Fin 4, sign (rot k) = 1 → rot k ∈ Vset := by unfold rot; decide
    have b : ∀ k : Fin 4, sign (refl k) = 1 → refl k ∈ Vset := by unfold refl; decide
    have c : ∀ g ∈ Vset, sign g = 1 ∧ ((∃ k : Fin 4, g = rot k) ∨ ∃ k : Fin 4, g = refl k) := by
      unfold rot refl; decide
    ext g
    constructor
    · rintro ⟨⟨k, rfl⟩ | ⟨k, rfl⟩, h⟩
      · exact a k (mem_alternatingGroup.1 h)
      · exact b k (mem_alternatingGroup.1 h)
    · intro h
      exact ⟨(c g h).2, mem_alternatingGroup.2 (c g h).1⟩

/-- `x.grp.permutations.alternating-group.15.solution` -/
theorem ex15 (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Nat.card (Dgon n) = 2 * n ∧
    (∀ g : Perm (Fin n), g ∈ Dgon n ↔ (∃ k, g = rot k) ∨ ∃ k, g = refl k) ∧
    (∀ k : Fin n, rot k = finRotate n ^ k.val ∧ sign (rot k) = (-1) ^ (k.val * (n - 1))) ∧
    sign (finRotate n) = (-1) ^ (n - 1) ∧
    -- n odd
    (Odd n → (∀ k : Fin n, sign (rot k) = 1) ∧
      ∀ k : Fin n, (Finset.univ.filter (fun i => refl k i = i)).card = 1 ∧
        sign (refl k) = (-1) ^ ((n - 1) / 2)) ∧
    (n % 4 = 1 → ∀ k : Fin n, sign (refl k) = 1) ∧
    (n % 4 = 3 → ∀ k : Fin n, sign (refl k) = -1) ∧
    -- n even
    (Even n → (∀ k : Fin n, sign (rot k) = 1 ↔ Even k.val) ∧ sign (finRotate n) = -1 ∧
      ∀ k : Fin n,
        ((∃ i, refl k i = i) → (Finset.univ.filter (fun i => refl k i = i)).card = 2 ∧
          sign (refl k) = (-1) ^ ((n - 2) / 2)) ∧
        ((¬ ∃ i, refl k i = i) → sign (refl k) = (-1) ^ (n / 2))) ∧
    (n % 4 = 0 → ∀ k : Fin n, ((∃ i, refl k i = i) → sign (refl k) = -1) ∧
      ((¬ ∃ i, refl k i = i) → sign (refl k) = 1)) ∧
    (n % 4 = 2 → ∀ k : Fin n, ((∃ i, refl k i = i) → sign (refl k) = 1) ∧
      ((¬ ∃ i, refl k i = i) → sign (refl k) = -1)) ∧
    -- the answer
    (Dgon n ≤ alternatingGroup (Fin n) ↔ n % 4 = 1) ∧
    (n % 4 ≠ 1 → Nat.card ↥(Dgon n ⊓ alternatingGroup (Fin n)) = n) ∧
    -- the triangle and the square
    (∀ g : Perm (Fin 3), g ∈ Dgon 3 ⊓ alternatingGroup (Fin 3) ↔ ∃ k : Fin 3, g = rot k) ∧
    Dgon 3 ⊓ alternatingGroup (Fin 3) = alternatingGroup (Fin 3) ∧
    Dgon 4 ⊓ alternatingGroup (Fin 4) = V := by
  have hrot : ∀ k : Fin n, sign (rot k) = (-1) ^ (k.val * (n - 1)) := fun k => by
    rw [sign_rot, mul_comm]
  have hpow : ∀ k : Fin n, rot k = finRotate n ^ k.val := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact rot_eq_pow m
  have hfr : sign (finRotate n) = (-1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sign_finRotate]
  have oddrot : n % 2 = 1 → ∀ k : Fin n, sign (rot k) = 1 := by
    intro h k
    rw [hrot]
    exact Even.neg_one_pow (Even.mul_left (Nat.even_iff.2 (by omega)) _)
  have oddref : n % 2 = 1 → ∀ k : Fin n, sign (refl k) = (-1) ^ ((n - 1) / 2) := fun h k =>
    sign_refl n k 1 (fix_odd n h k)
  have r1 : n % 4 = 1 → ∀ k : Fin n, sign (refl k) = 1 := by
    intro h k
    rw [oddref (by omega)]
    exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  have r3 : n % 4 = 3 → ∀ k : Fin n, sign (refl k) = -1 := by
    intro h k
    rw [oddref (by omega)]
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  have evrot : n % 2 = 0 → ∀ k : Fin n, sign (rot k) = 1 ↔ Even k.val := by
    intro h k
    have o : Odd (n - 1) := Nat.odd_iff.2 (by omega)
    rw [hrot, mul_comm, pow_mul, o.neg_one_pow]
    exact neg_one_pow_eq_one_iff_even (by decide)
  have evref : n % 2 = 0 → ∀ k : Fin n,
      ((∃ i, refl k i = i) → (Finset.univ.filter (fun i => refl k i = i)).card = 2 ∧
          sign (refl k) = (-1) ^ ((n - 2) / 2)) ∧
      ((¬ ∃ i, refl k i = i) → sign (refl k) = (-1) ^ (n / 2)) := by
    intro h k
    rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
    · have c := fix_even_even n h k hk
      refine ⟨fun _ => ⟨c, sign_refl n k 2 c⟩, fun hne => absurd ?_ hne⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [c]; norm_num :
        0 < (Finset.univ.filter (fun i : Fin n => k - i = i)).card)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · have c := fix_even_odd n h k hk
      refine ⟨fun ⟨i, hi⟩ => ?_, fun _ => by simpa using sign_refl n k 0 c⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at c
      exact absurd hi (c (Finset.mem_univ i))
  have ev0 : n % 4 = 0 → ∀ k : Fin n, ((∃ i, refl k i = i) → sign (refl k) = -1) ∧
      ((¬ ∃ i, refl k i = i) → sign (refl k) = 1) := by
    intro h k
    have := evref (by omega) k
    constructor
    · intro e
      rw [(this.1 e).2]
      exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    · intro e
      rw [this.2 e]
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  have ev2 : n % 4 = 2 → ∀ k : Fin n, ((∃ i, refl k i = i) → sign (refl k) = 1) ∧
      ((¬ ∃ i, refl k i = i) → sign (refl k) = -1) := by
    intro h k
    have := evref (by omega) k
    constructor
    · intro e
      rw [(this.1 e).2]
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    · intro e
      rw [this.2 e]
      exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  have v1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have main : Dgon n ≤ alternatingGroup (Fin n) ↔ n % 4 = 1 := by
    constructor
    · intro h
      have hr := mem_alternatingGroup.1 (h (Or.inl ⟨1, rfl⟩ : rot 1 ∈ Dgon n))
      have hodd : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have := (evrot e 1).1 hr
          rw [v1] at this
          exact absurd this (by decide)
        · exact e
      by_contra h4
      have h0 := mem_alternatingGroup.1 (h (Or.inr ⟨0, rfl⟩ : refl 0 ∈ Dgon n))
      rw [r3 (by omega)] at h0
      exact absurd h0 (by decide)
    · rintro h g (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact mem_alternatingGroup.2 (oddrot (by omega) k)
      · exact mem_alternatingGroup.2 (r1 h k)
  refine ⟨Dgon_card n hn, Dgon_mem n, fun k => ⟨hpow k, hrot k⟩, hfr, ?_, r1, r3, ?_, ev0, ev2,
    main, ?_, ex15_small⟩
  · intro h
    have h' := Nat.odd_iff.1 h
    exact ⟨oddrot h', fun k => ⟨fix_odd n h' k, oddref h' k⟩⟩
  · intro h
    have h' := Nat.even_iff.1 h
    refine ⟨evrot h', ?_, evref h'⟩
    rw [hfr]
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  · intro h4
    let s : Dgon n →* ℤˣ := sign.comp (Dgon n).subtype
    have hs : Function.Surjective s := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one s⟩
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · refine ⟨⟨rot 1, Or.inl ⟨1, rfl⟩⟩, ?_⟩
        change sign (rot (1 : Fin n)) = -1
        rcases Int.units_eq_one_or (sign (rot (1 : Fin n))) with h | h
        · have := (evrot e 1).1 h
          rw [v1] at this
          exact absurd this (by decide)
        · exact h
      · exact ⟨⟨refl 0, Or.inr ⟨0, rfl⟩⟩, r3 (by omega) 0⟩
    have hker := s.ker.card_mul_index
    rw [index_ker, MonoidHom.range_eq_top.2 hs, card_top, Dgon_card n hn] at hker
    have e2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    have e : s.ker = (alternatingGroup (Fin n)).subgroupOf (Dgon n) := by
      ext g
      simp [s, MonoidHom.mem_ker, mem_subgroupOf, mem_alternatingGroup]
    rw [e2, e] at hker
    have e3 : Nat.card ((alternatingGroup (Fin n)).subgroupOf (Dgon n))
        = Nat.card ↥(Dgon n ⊓ alternatingGroup (Fin n)) := by
      rw [← inf_subgroupOf_left]
      exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
    omega


/-! ### Exercise 16 -/

lemma parity_types (s : Multiset ℕ) :
    ((-1 : ℤˣ) ^ (s.sum + s.card)) = (-1) ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons,
      show a + s.sum + (s.card + 1) = (s.sum + s.card) + (a + 1) by omega, pow_add, ih]
    rcases Nat.even_or_odd a with h | h
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, pow_succ _ (Multiset.card _),
        (h.add_one).neg_one_pow]
    · rw [Multiset.filter_cons_of_neg _ (Nat.not_even_iff_odd.2 h), (h.add_one).neg_one_pow,
        mul_one]

lemma sign_types {α : Type*} [DecidableEq α] [Fintype α] (g : Perm α) :
    sign g = (-1) ^ (g.cycleType.filter Even).card := by
  rw [sign_of_cycleType, parity_types]

lemma exists_alt_order (n k : ℕ) (g : Perm (Fin n)) (h1 : sign g = 1) (h2 : orderOf g = k) :
    ∃ x : alternatingGroup (Fin n), orderOf x = k :=
  ⟨⟨g, mem_alternatingGroup.2 h1⟩, by rw [orderOf_mk, h2]⟩

/-- The criterion for elements of order `k`, in terms of cycle lengths. -/
lemma alt_order_iff (n k : ℕ) :
    (∃ x : alternatingGroup (Fin n), orderOf x = k) ↔
      ∃ s : Multiset ℕ, (∀ a ∈ s, 2 ≤ a) ∧ s.sum ≤ n ∧ s.lcm = k ∧ Even (s.filter Even).card := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : Perm (Fin n)).cycleType, fun a ha => two_le_of_mem_cycleType ha, ?_, ?_, ?_⟩
    · rw [sum_cycleType]
      exact le_trans (Finset.card_le_univ _) (by simp)
    · rw [lcm_cycleType, orderOf_coe, hx]
    · have h := mem_alternatingGroup.1 x.2
      rw [sign_types] at h
      exact (neg_one_pow_eq_one_iff_even (by decide)).1 h
  · rintro ⟨s, h2, hs, hl, he⟩
    obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (α := Fin n) (m := s)).2
      ⟨by simpa using hs, h2⟩
    refine exists_alt_order n k g ?_ ?_
    · rw [sign_types, hg]; exact he.neg_one_pow
    · rw [← lcm_cycleType, hg, hl]

lemma two_pow_case (a : ℕ) (ha : 1 ≤ a) (g : Perm (Fin (2 ^ a))) (hg : orderOf g = 2 ^ a) :
    g.IsCycle ∧ g.supportFinset = Finset.univ ∧ sign g = -1 := by
  have h1 : g.cycleType.lcm = 2 ^ a := by rw [lcm_cycleType, hg]
  have hsum : g.cycleType.sum ≤ 2 ^ a := by
    rw [sum_cycleType]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hmem : 2 ^ a ∈ g.cycleType := by
    by_contra h
    have : g.cycleType.lcm ∣ 2 ^ (a - 1) := by
      rw [Multiset.lcm_dvd]
      intro b hb
      have hb2 : b ∣ 2 ^ a := h1 ▸ Multiset.dvd_lcm hb
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hb2
      have : i ≠ a := fun e => h (e ▸ hb)
      exact pow_dvd_pow 2 (by omega)
    rw [h1, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at this
    omega
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have ht0 : t = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have : 2 ≤ b := two_le_of_mem_cycleType (σ := g) (ht ▸ Multiset.mem_cons_of_mem hb)
    have := Multiset.le_sum_of_mem hb
    rw [ht, Multiset.sum_cons] at hsum
    omega
  rw [ht0] at ht
  have hc : g.IsCycle := by rw [← card_cycleType_eq_one, ht]; rfl
  have hs : g.supportFinset.card = 2 ^ a := by rw [← sum_cycleType, ht]; simp
  refine ⟨hc, Finset.eq_univ_of_card _ (by simpa using hs), ?_⟩
  rw [hc.sign, hs, Even.neg_one_pow]
  exact (even_two.pow_of_ne_zero (by omega))

lemma six_case (g : Perm (Fin 6)) (hg : orderOf g = 6) :
    (g.cycleType = {6} ∨ g.cycleType = {3, 2}) ∧ sign g = -1 := by
  have h1 : g.cycleType.lcm = 6 := by rw [lcm_cycleType, hg]
  have hsum : g.cycleType.sum ≤ 6 := by
    rw [sum_cycleType]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hpart : ∀ b ∈ g.cycleType, b = 2 ∨ b = 3 ∨ b = 6 := by
    intro b hb
    have hd : b ∣ 6 := h1 ▸ Multiset.dvd_lcm hb
    have := Nat.le_of_dvd (by norm_num) hd
    have := two_le_of_mem_cycleType hb
    interval_cases b <;> omega
  have types : g.cycleType = {6} ∨ g.cycleType = {3, 2} := by
    by_cases h6 : 6 ∈ g.cycleType
    · left
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h6
      have ht0 : t = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro b hb
        have : 2 ≤ b := two_le_of_mem_cycleType (σ := g) (ht ▸ Multiset.mem_cons_of_mem hb)
        have := Multiset.le_sum_of_mem hb
        rw [ht, Multiset.sum_cons] at hsum
        omega
      rw [ht, ht0]; rfl
    right
    have h3 : 3 ∈ g.cycleType := by
      by_contra h
      have : g.cycleType.lcm ∣ 2 := by
        rw [Multiset.lcm_dvd]
        intro b hb
        rcases hpart b hb with rfl | rfl | rfl
        · exact dvd_rfl
        · exact absurd hb h
        · exact absurd hb h6
      rw [h1] at this
      exact absurd this (by decide)
    have h2 : 2 ∈ g.cycleType := by
      by_contra h
      have : g.cycleType.lcm ∣ 3 := by
        rw [Multiset.lcm_dvd]
        intro b hb
        rcases hpart b hb with rfl | rfl | rfl
        · exact absurd hb h
        · exact dvd_rfl
        · exact absurd hb h6
      rw [h1] at this
      exact absurd this (by decide)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h3
    rw [ht, Multiset.mem_cons] at h2
    obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem (h2.resolve_left (by decide))
    have hu0 : u = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro b hb
      have : 2 ≤ b := two_le_of_mem_cycleType (σ := g)
        (ht ▸ Multiset.mem_cons_of_mem (hu ▸ Multiset.mem_cons_of_mem hb))
      have := Multiset.le_sum_of_mem hb
      rw [ht, hu, Multiset.sum_cons, Multiset.sum_cons] at hsum
      omega
    rw [ht, hu, hu0]; rfl
  refine ⟨types, ?_⟩
  rw [sign_of_cycleType]
  rcases types with h | h <;> rw [h] <;> decide

lemma even_exists (n : ℕ) (hn : n ≠ 0) (he : Even n) (hp : ¬ ∃ a, n = 2 ^ a) (h6 : n ≠ 6) :
    ∃ x : alternatingGroup (Fin n), orderOf x = n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    subst this
    rw [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.2 hm) he
  have hm' := Nat.odd_iff.1 hm
  have hm1 : m ≠ 1 := fun e => hp ⟨a, by rw [e, mul_one]⟩
  have hm3 : 3 ≤ m := by omega
  have hA : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hineq : 2 ^ a + m + 2 ≤ 2 ^ a * m := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      have : m ≠ 3 := fun e => h6 (by rw [e]; rfl)
      omega
    · have h4 : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
      nlinarith
  rw [alt_order_iff]
  refine ⟨{2 ^ a, m, 2}, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> omega
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  · simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton, normalize_eq,
      lcm_eq_nat_lcm]
    have c : Nat.Coprime (2 ^ a) m :=
      Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
    have d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right _ _)
        (Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_of_dvd_left d m))
    · exact c.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        (dvd_trans (Nat.dvd_lcm_left m 2) (Nat.dvd_lcm_right _ _))
  · have e1 : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    have e2 : ¬ Even m := Nat.not_even_iff_odd.2 hm
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.filter_cons_of_pos _ e1, Multiset.filter_cons_of_neg _ e2,
      Multiset.filter_singleton, ite_eq_left even_two]
    exact ⟨1, rfl⟩

/-- `x.grp.permutations.alternating-group.16.solution` -/
theorem ex16 :
    -- the answer (`n ≥ 1`)
    (∀ n : ℕ, 1 ≤ n → ((∃ x : alternatingGroup (Fin n), orderOf x = n) ↔
      Odd n ∨ ((¬ ∃ a, n = 2 ^ a) ∧ n ≠ 6))) ∧
    -- (a)
    (∀ n : ℕ, 2 ≤ n → Odd n → (finRotate n).IsCycle ∧ orderOf (finRotate n) = n ∧
      sign (finRotate n) = 1) ∧
    -- (b)
    (∀ a : ℕ, 1 ≤ a → ∀ g : Perm (Fin (2 ^ a)), orderOf g = 2 ^ a →
      g.IsCycle ∧ g.supportFinset = Finset.univ ∧ sign g = -1) ∧
    (∀ g : Perm (Fin 6), orderOf g = 6 →
      (g.cycleType = {6} ∨ g.cycleType = {3, 2}) ∧ sign g = -1) ∧
    (sign (c3 (0 : Fin 10) 1 2 * swap 2 3 * swap 3 4 * swap 5 6 * swap 7 8) = 1 ∧
      orderOf (c3 (0 : Fin 10) 1 2 * swap 2 3 * swap 3 4 * swap 5 6 * swap 7 8) = 10) ∧
    (∃ x : alternatingGroup (Fin 12), orderOf x = 12) ∧
    -- any order `k`
    (∀ n k : ℕ, (∃ x : alternatingGroup (Fin n), orderOf x = k) ↔
      ∃ s : Multiset ℕ, (∀ a ∈ s, 2 ≤ a) ∧ s.sum ≤ n ∧ s.lcm = k ∧
        Even (s.filter Even).card) := by
  have odd_case : ∀ n : ℕ, 2 ≤ n → Odd n → (finRotate n).IsCycle ∧ orderOf (finRotate n) = n ∧
      sign (finRotate n) = 1 := by
    intro n hn ho
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hc := isCycle_finRotate (n := m)
    refine ⟨hc, ?_, ?_⟩
    · rw [hc.orderOf, supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]
    · rw [sign_finRotate]
      have := Nat.odd_iff.1 ho
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  have h12 : ∃ x : alternatingGroup (Fin 12), orderOf x = 12 := by
    refine even_exists 12 (by norm_num) (by decide) ?_ (by norm_num)
    rintro ⟨a, ha⟩
    have : a < 4 := by
      by_contra h
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ a by omega)
      omega
    interval_cases a <;> omega
  have h10 : orderOf (c3 (0 : Fin 10) 1 2 * swap 2 3 * swap 3 4 * swap 5 6 * swap 7 8) = 10 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  refine ⟨?_, odd_case, two_pow_case, six_case, ⟨by decide, h10⟩, h12, alt_order_iff⟩
  intro n hn
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with he | ho
    swap
    · exact Or.inl ho
    refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      have ha : 1 ≤ a := by
        by_contra h
        have : a = 0 := by omega
        subst this
        exact absurd he (by decide)
      have h := (two_pow_case a ha x (by rw [orderOf_coe, hx])).2.2
      rw [mem_alternatingGroup.1 x.2] at h
      exact absurd h (by decide)
    · rintro rfl
      have h := (six_case x (by rw [orderOf_coe, hx])).2
      rw [mem_alternatingGroup.1 x.2] at h
      exact absurd h (by decide)
  · intro h
    by_cases ho : Odd n
    · by_cases h1 : n = 1
      · subst h1
        exact ⟨1, orderOf_one⟩
      obtain ⟨_, o, s⟩ := odd_case n (by omega) ho
      exact exists_alt_order n n _ s o
    · obtain ⟨hp, h6⟩ := h.resolve_left ho
      exact even_exists n (by omega) (Nat.not_odd_iff_even.1 ho) hp h6

/-! ### Exercise 17 -/

/-- `(012)` and the 3-cycles `(a b k)` with `a, b < k` give the whole alternating group. -/
lemma grow {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (Perm (Fin n)))
    (h0 : c3 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H)
    (hstep : ∀ k : Fin n, 3 ≤ k.val → ∃ a b : Fin n, a.val < k.val ∧ b.val < k.val ∧ a ≠ b ∧
      c3 a b k ∈ H) :
    alternatingGroup (Fin n) ≤ H := by
  have key : ∀ m : ℕ, 3 ≤ m → m ≤ n → ∀ x y z : Fin n, x.val < m → y.val < m → z.val < m →
      x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ H := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _ x y z hx hy hz hxy hxz hyz
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      let p2 : Fin n := ⟨2, by omega⟩
      have mem : ∀ w : Fin n, w.val < 3 → w ∈ ({p0, p1, p2} : Finset (Fin n)) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p0, p1, p2]
        omega
      refine full_of_pair (H := H) (Ω := {p0, p1, p2}) (a := p0) (b := p1) (by simp) (by simp)
        (by simp [p0, p1, Fin.ext_iff]) ?_ x (mem x hx) y (mem y hy) z (mem z hz) hxy hxz hyz
      intro w hw w0 w1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl w0
      · exact absurd rfl w1
      · exact h0
    | succ m hm ih =>
      intro hmn x y z hx hy hz hxy hxz hyz
      let k : Fin n := ⟨m, by omega⟩
      obtain ⟨a, b, ha, hb, hab, hk⟩ := hstep k hm
      let Ω : Finset (Fin n) := Finset.univ.filter (fun w => w.val < m + 1)
      have mem : ∀ w : Fin n, w.val < m + 1 → w ∈ Ω := fun w hw => by simp [Ω]; omega
      have ha' : a.val < m := ha
      have hb' : b.val < m := hb
      refine full_of_pair (H := H) (Ω := Ω) (a := a) (b := b) (mem a (by omega))
        (mem b (by omega)) hab ?_ x (mem x hx) y (mem y hy) z (mem z hz) hxy hxz hyz
      intro w hw wa wb
      have hw' : w.val < m + 1 := (Finset.mem_filter.1 hw).2
      by_cases h : w.val < m
      · exact ih (by omega) a b w ha' hb' h hab wa.symm wb.symm
      · have : w = k := by
          apply Fin.ext
          change w.val = m
          omega
        rw [this]; exact hk
  apply alt_le_of_all
  intro x y z hxy hxz hyz
  exact key n hn le_rfl x y z x.isLt y.isLt z.isLt hxy hxz hyz

/-- The cycle `(2 3 ... n)`, fixing the first point. -/
def dcyc (m : ℕ) : Perm (Fin (m + 1)) := decomposeFin.symm (0, finRotate m)

lemma dcyc_zero (m : ℕ) : dcyc m 0 = 0 := by simp [dcyc]

lemma dcyc_succ (m : ℕ) (i : Fin m) : dcyc m i.succ = (finRotate m i).succ := by
  simp [dcyc]

lemma dcyc_pow (m : ℕ) (j : ℕ) (i : Fin m) :
    (dcyc m ^ j) i.succ = ((finRotate m ^ j) i).succ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', Perm.mul_apply, ih, dcyc_succ, Perm.mul_apply]

open Fin.NatCast in
lemma rotate_pow_apply (m j : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1) ^ j) i = i + (j : Fin (m + 1)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

lemma rotate_pow_val (m j i : ℕ) (hi : i < m + 1) (h : i + j < m + 1) :
    (finRotate (m + 1) ^ j) ⟨i, hi⟩ = ⟨i + j, h⟩ := by
  rw [rotate_pow_apply]
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast]
  change (i + j % (m + 1)) % (m + 1) = i + j
  rw [Nat.mod_eq_of_lt (show j < m + 1 by omega), Nat.mod_eq_of_lt h]

/-- `(012)` and the `n`-cycle generate at least `A_n`. -/
lemma rotate_gen (m : ℕ) :
    alternatingGroup (Fin (m + 3)) ≤
      closure {c3 (0 : Fin (m + 3)) 1 2, finRotate (m + 3)} := by
  set H := closure {c3 (0 : Fin (m + 3)) 1 2, finRotate (m + 3)} with hH
  have hu : c3 (0 : Fin (m + 3)) 1 2 ∈ H := subset_closure (by simp)
  have hr : finRotate (m + 3) ∈ H := subset_closure (by simp)
  have e0 : (0 : Fin (m + 3)) = ⟨0, by omega⟩ := rfl
  have e1 : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := rfl
  have e2 : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := rfl
  have cons : ∀ i : ℕ, (h : i + 2 < m + 3) →
      c3 (⟨i, by omega⟩ : Fin (m + 3)) ⟨i + 1, by omega⟩ ⟨i + 2, h⟩ ∈ H := by
    intro i h
    have m1 := mul_mem (mul_mem (pow_mem hr i) hu) (inv_mem (pow_mem hr i))
    rw [c3_conj, e0, e1, e2, rotate_pow_val (m + 2) i 0 (by omega) (by omega),
      rotate_pow_val (m + 2) i 1 (by omega) (by omega),
      rotate_pow_val (m + 2) i 2 (by omega) (by omega)] at m1
    simpa only [zero_add, add_comm 1 i, add_comm 2 i] using m1
  refine grow (by omega) H (cons 0 (by omega)) ?_
  intro k hk
  have := k.isLt
  refine ⟨⟨k.val - 2, by omega⟩, ⟨k.val - 1, by omega⟩, by change k.val - 2 < k.val; omega,
    by change k.val - 1 < k.val; omega, by rw [Ne, Fin.ext_iff]; change ¬ (k.val - 2 = k.val - 1); omega, ?_⟩
  have h := cons (k.val - 2) (by omega)
  have a1 : (⟨k.val - 2 + 1, by omega⟩ : Fin (m + 3)) = ⟨k.val - 1, by omega⟩ :=
    Fin.ext (by change k.val - 2 + 1 = k.val - 1; omega)
  have a2 : (⟨k.val - 2 + 2, by omega⟩ : Fin (m + 3)) = k :=
    Fin.ext (by change k.val - 2 + 2 = k.val; omega)
  rwa [a1, a2] at h

lemma dcyc_gen (m : ℕ) :
    alternatingGroup (Fin (m + 3)) ≤ closure {c3 (0 : Fin (m + 3)) 1 2, dcyc (m + 2)} := by
  set H := closure {c3 (0 : Fin (m + 3)) 1 2, dcyc (m + 2)} with hH
  have hu : c3 (0 : Fin (m + 3)) 1 2 ∈ H := subset_closure (by simp)
  have hr : dcyc (m + 2) ∈ H := subset_closure (by simp)
  have cons : ∀ i : ℕ, (h : i + 2 < m + 3) →
      c3 (0 : Fin (m + 3)) ⟨i + 1, by omega⟩ ⟨i + 2, h⟩ ∈ H := by
    intro i h
    have m1 := mul_mem (mul_mem (pow_mem hr i) hu) (inv_mem (pow_mem hr i))
    have z : (dcyc (m + 2) ^ i) 0 = 0 := Perm.pow_apply_eq_self_of_apply_eq_self (dcyc_zero _) i
    have o : (dcyc (m + 2) ^ i) 1 = ⟨i + 1, by omega⟩ := by
      rw [show (1 : Fin (m + 3)) = (⟨0, by omega⟩ : Fin (m + 2)).succ from rfl, dcyc_pow,
        rotate_pow_val (m + 1) i 0 (by omega) (by omega)]
      apply Fin.ext
      change 0 + i + 1 = i + 1
      omega
    have t : (dcyc (m + 2) ^ i) 2 = ⟨i + 2, h⟩ := by
      rw [show (2 : Fin (m + 3)) = (⟨1, by omega⟩ : Fin (m + 2)).succ from rfl, dcyc_pow,
        rotate_pow_val (m + 1) i 1 (by omega) (by omega)]
      apply Fin.ext
      change 1 + i + 1 = i + 2
      omega
    rwa [c3_conj, z, o, t] at m1
  refine grow (by omega) H (cons 0 (by omega)) ?_
  intro k hk
  have := k.isLt
  refine ⟨0, ⟨k.val - 1, by omega⟩, by change 0 < k.val; omega,
    by change k.val - 1 < k.val; omega, by rw [Ne, Fin.ext_iff]; change ¬ 0 = k.val - 1; omega, ?_⟩
  have h := cons (k.val - 2) (by omega)
  have a1 : (⟨k.val - 2 + 1, by omega⟩ : Fin (m + 3)) = ⟨k.val - 1, by omega⟩ :=
    Fin.ext (by change k.val - 2 + 1 = k.val - 1; omega)
  have a2 : (⟨k.val - 2 + 2, by omega⟩ : Fin (m + 3)) = k :=
    Fin.ext (by change k.val - 2 + 2 = k.val; omega)
  rwa [a1, a2] at h

/-- `x.grp.permutations.alternating-group.17.solution` -/
theorem ex17 :
    -- (a)
    (∀ m : ℕ, Odd (m + 3) →
      closure {c3 (0 : Fin (m + 3)) 1 2, finRotate (m + 3)} = alternatingGroup (Fin (m + 3))) ∧
    -- (b)
    (∀ m : ℕ, Even (m + 3) →
      closure {c3 (0 : Fin (m + 3)) 1 2, dcyc (m + 2)} = alternatingGroup (Fin (m + 3))) ∧
    -- the second generator of (b) is the cycle (2 3 ... n)
    (∀ m : ℕ, dcyc (m + 2) 0 = 0 ∧
      (∀ i : ℕ, (h : i + 2 < m + 3) → dcyc (m + 2) ⟨i + 1, by omega⟩ = ⟨i + 2, h⟩) ∧
      dcyc (m + 2) (Fin.last (m + 2)) = 1) ∧
    -- for even n the pair of (a) generates S_n
    (∀ m : ℕ, Even (m + 4) →
      closure {c3 (0 : Fin (m + 4)) 1 2, finRotate (m + 4)} = ⊤) := by
  have h3 : ∀ m : ℕ, c3 (0 : Fin (m + 3)) 1 2 ∈ alternatingGroup (Fin (m + 3)) := fun m =>
    c3_even (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff, Fin.val_two, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
      (by simp [Fin.ext_iff, Fin.val_two, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m ho
    refine le_antisymm ?_ (rotate_gen m)
    rw [closure_le]
    rintro g (rfl | rfl)
    · exact h3 m
    · rw [SetLike.mem_coe, mem_alternatingGroup, sign_finRotate]
      have := Nat.odd_iff.1 ho
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  · intro m he
    refine le_antisymm ?_ (dcyc_gen m)
    rw [closure_le]
    rintro g (rfl | rfl)
    · exact h3 m
    · rw [SetLike.mem_coe, mem_alternatingGroup, dcyc, decomposeFin.symm_sign, ite_eq_left rfl,
        one_mul, sign_finRotate]
      have := Nat.even_iff.1 he
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  · intro m
    refine ⟨dcyc_zero _, ?_, ?_⟩
    · intro i h
      rw [show (⟨i + 1, by omega⟩ : Fin (m + 3)) = (⟨i, by omega⟩ : Fin (m + 2)).succ from rfl,
        dcyc_succ, finRotate_of_lt (by omega)]
      rfl
    · rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ from rfl, dcyc_succ, finRotate_last]
      rfl
  · intro m he
    set H := closure {c3 (0 : Fin (m + 4)) 1 2, finRotate (m + 4)}
    have hA : alternatingGroup (Fin (m + 4)) ≤ H := rotate_gen (m + 1)
    have hr : finRotate (m + 4) ∈ H := subset_closure (by simp)
    have hs : sign (finRotate (m + 4)) = -1 := by
      rw [sign_finRotate]
      have := Nat.even_iff.1 he
      exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [eq_top_iff]
    intro g _
    rcases Int.units_eq_one_or (sign g) with h | h
    · exact hA (mem_alternatingGroup.2 h)
    · have : g * (finRotate (m + 4))⁻¹ ∈ H := by
        apply hA
        rw [mem_alternatingGroup, Perm.sign_mul, sign_inv, h, hs]
        decide
      simpa using mul_mem this hr

/-! ### Exercise 18 -/

/-- `x.grp.permutations.alternating-group.18.solution` -/
theorem ex18 (n : ℕ) (hn : 3 ≤ n) (T : Set (Perm (Fin n))) (hT : ∀ t ∈ T, t.IsThreeCycle)
    (htr : ∀ i j : Fin n, ∃ g ∈ closure T, g i = j) :
    closure T = alternatingGroup (Fin n) := by
  set G := closure T with hG
  have hsub : G ≤ alternatingGroup (Fin n) := by
    rw [hG, closure_le]
    exact fun t ht => (hT t ht).mem_alternatingGroup
  refine le_antisymm hsub (alt_le_of_all ?_)
  let Full : Finset (Fin n) → Prop := fun Ω => ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω,
    x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ G
  -- some element of `T` moves a point of `Ω` and a point outside
  have cross : ∀ Ω : Finset (Fin n), Ω.Nonempty → Ω ≠ Finset.univ →
      ∃ t ∈ T, ∃ i j, i ∈ Ω ∧ j ∉ Ω ∧ t i ≠ i ∧ t j ≠ j := by
    intro Ω hne hun
    by_contra hcon
    have inv : ∀ t ∈ T, ∀ i, (t i ∈ Ω ↔ i ∈ Ω) := by
      intro t ht i
      by_cases hm : t i = i
      · rw [hm]
      have hm' : t (t i) ≠ t i := fun e => hm (t.injective e)
      constructor
      · intro h1
        by_contra h2
        exact hcon ⟨t, ht, t i, i, h1, h2, hm', hm⟩
      · intro h1
        by_contra h2
        exact hcon ⟨t, ht, i, t i, h1, h2, hm, hm'⟩
    have invG : ∀ g ∈ G, ∀ i, (g i ∈ Ω ↔ i ∈ Ω) := by
      intro g hg
      induction hg using closure_induction with
      | mem t ht => exact inv t ht
      | one => simp
      | mul a b _ _ ha hb => intro i; rw [Perm.mul_apply, ha, hb]
      | inv a _ ha =>
        intro i
        have := ha (a⁻¹ i)
        rw [show a (a⁻¹ i) = i from a.apply_symm_apply i] at this
        exact this.symm
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ : ∃ j, j ∉ Ω := by
      by_contra h
      exact hun (Finset.eq_univ_iff_forall.2 (by simpa using h))
    obtain ⟨g, hg, e⟩ := htr i j
    exact hj (e ▸ (invG g hg i).2 hi)
  -- Case 1: a 3-cycle with two points inside and one outside enlarges a full set
  have case1 : ∀ Ω : Finset (Fin n), Full Ω → ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ x, a ≠ b → x ∉ Ω →
      c3 a b x ∈ G → Full (insert x Ω) := by
    intro Ω hF a ha b hb x hab hx hm
    refine full_of_pair (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab ?_
    intro y hy ya yb
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hm
    · exact hF a ha b hb y hy hab ya.symm yb.symm
  have step : ∀ Ω : Finset (Fin n), Full Ω → 3 ≤ Ω.card → Ω ≠ Finset.univ →
      ∃ Ω' : Finset (Fin n), Full Ω' ∧ Ω.card < Ω'.card := by
    intro Ω hF hc hun
    have done : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ x, a ≠ b → x ∉ Ω → c3 a b x ∈ G →
        ∃ Ω' : Finset (Fin n), Full Ω' ∧ Ω.card < Ω'.card := by
      intro a ha b hb x hab hx hm
      refine ⟨insert x Ω, case1 Ω hF a ha b hb x hab hx hm, ?_⟩
      rw [Finset.card_insert_of_notMem hx]
      omega
    obtain ⟨t, ht, i, j, hi, hj, ti, tj⟩ := cross Ω (Finset.card_pos.1 (by omega)) hun
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := three_form (hT t ht)
    have htG : c3 a b c ∈ G := e ▸ subset_closure ht
    have moved : ∀ w, t w ≠ w → w = a ∨ w = b ∨ w = c := by
      intro w hw
      rw [e, c3_apply hab hac hbc] at hw
      split_ifs at hw with h1 h2 h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exact absurd rfl hw
    -- a rotation of the 3-cycle with exactly its first point, or its first two points, inside
    have rots : c3 b c a ∈ G ∧ c3 c a b ∈ G := by
      have r1 := c3_rot hab hac hbc
      have r2 := c3_rot hbc hab.symm hac.symm
      exact ⟨r1 ▸ htG, r2 ▸ r1 ▸ htG⟩
    have case2 : ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r → c3 p q r ∈ G → p ∈ Ω → q ∉ Ω →
        r ∉ Ω → ∃ Ω' : Finset (Fin n), Full Ω' ∧ Ω.card < Ω'.card := by
      intro p q r pq pr qr hm hp hq hr
      have h2 : 1 < (Ω.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.1 h2
      rw [Finset.mem_erase] at hu hv
      obtain ⟨up, hu⟩ := hu
      obtain ⟨vp, hv⟩ := hv
      have hg : c3 p u v ∈ G := hF p hp u hu v hv up.symm vp.symm uv
      have hs := mul_mem (mul_mem hg hm) (inv_mem hg)
      rw [c3_conj] at hs
      have e1 : c3 p u v p = u := by rw [c3_apply up.symm vp.symm uv]; simp
      have qu : q ≠ u := fun h => hq (h ▸ hu)
      have qv : q ≠ v := fun h => hq (h ▸ hv)
      have ru : r ≠ u := fun h => hr (h ▸ hu)
      have rv : r ≠ v := fun h => hr (h ▸ hv)
      have e2 : c3 p u v q = q := by
        rw [c3_apply up.symm vp.symm uv]; simp [pq.symm, qu, qv]
      have e3 : c3 p u v r = r := by
        rw [c3_apply up.symm vp.symm uv]; simp [pr.symm, ru, rv]
      rw [e1, e2, e3] at hs
      have hts := mul_mem hm (inv_mem hs)
      have uq : u ≠ q := qu.symm
      have ur : u ≠ r := ru.symm
      have pu : p ≠ u := up.symm
      have calc1 : c3 p q r * (c3 u q r)⁻¹ = c3 u p q := by
        rw [c3_inv uq ur qr]
        ext w
        rw [Perm.mul_apply, c3_apply uq.symm qr ur, c3_apply pq pr qr, c3_apply pu.symm uq pq]
        have qp := pq.symm
        have rp := pr.symm
        have rq := qr.symm
        by_cases h1 : w = p
        · subst h1; simp [*]
        by_cases h2 : w = q
        · subst h2; simp [*]
        by_cases h3 : w = r
        · subst h3; simp [*]
        by_cases h4 : w = u
        · subst h4; simp [*]
        simp [*]
      rw [calc1] at hts
      exact done u hu p hp q up (hq) hts
    by_cases ha : a ∈ Ω <;> by_cases hb : b ∈ Ω <;> by_cases hc' : c ∈ Ω
    · rcases moved j tj with rfl | rfl | rfl <;> contradiction
    · exact done a ha b hb c hab hc' htG
    · exact done c hc' a ha b hac.symm hb rots.2
    · exact case2 a b c hab hac hbc htG ha hb hc'
    · exact done b hb c hc' a hbc ha rots.1
    · exact case2 b c a hbc hab.symm hac.symm rots.1 hb hc' ha
    · exact case2 c a b hac.symm hbc.symm hab rots.2 hc' ha hb
    · rcases moved i ti with rfl | rfl | rfl <;> contradiction
  have full_univ : Full Finset.univ := by
    have : ∀ d : ℕ, ∀ Ω : Finset (Fin n), Full Ω → 3 ≤ Ω.card → n - Ω.card = d →
        Full Finset.univ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro Ω hF hc hd
        by_cases hu : Ω = Finset.univ
        · exact hu ▸ hF
        obtain ⟨Ω', hF', hlt⟩ := step Ω hF hc hu
        have := Finset.card_le_univ Ω'
        rw [Fintype.card_fin] at this
        exact ih (n - Ω'.card) (by omega) Ω' hF' (by omega) rfl
    -- `T` is not empty
    have hne : T.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro h
      obtain ⟨g, hg, e⟩ := htr ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hG, h, Subgroup.closure_empty, mem_bot] at hg
      rw [hg, Perm.one_apply, Fin.ext_iff] at e
      exact absurd e (by simp)
    obtain ⟨t, ht⟩ := hne
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := three_form (hT t ht)
    have htG : c3 a b c ∈ G := e ▸ subset_closure ht
    have hF : Full {a, b, c} := by
      refine full_of_pair (a := a) (b := b) (by simp) (by simp) hab ?_
      intro y hy ya yb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd rfl ya
      · exact absurd rfl yb
      · exact htG
    have hc : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    exact this _ _ hF (by omega) rfl
  intro x y z hxy hxz hyz
  exact full_univ x (Finset.mem_univ _) y (Finset.mem_univ _) z (Finset.mem_univ _) hxy hxz hyz

/-! ### Exercise 19 -/

/-- The subgroup of (d): the four-element group generated by `(12)` and `(34)`. -/
def Kset : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

def Kgp : Subgroup (Perm (Fin 4)) where
  carrier := {g | g ∈ Kset}
  one_mem' := show (1 : Perm (Fin 4)) ∈ Kset by decide
  mul_mem' := by
    have : ∀ a ∈ Kset, ∀ b ∈ Kset, a * b ∈ Kset := by decide
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ Kset, a⁻¹ ∈ Kset := by decide
    exact fun {a} ha => this a ha

instance : DecidablePred (· ∈ Kgp) := fun g => inferInstanceAs (Decidable (g ∈ Kset))

/-- `x.grp.permutations.alternating-group.19.solution` -/
theorem ex19 :
    -- (a) false
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let t : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩
      (zpowers t : Set (Perm (Fin n))) = {1, t} ∧ Nat.card (zpowers t) = 2 ∧ sign t = -1 ∧
        ¬ zpowers t ≤ alternatingGroup (Fin n)) ∧
    -- (b) true
    (∀ (n : ℕ) (N : Subgroup (Perm (Fin n))) [N.Normal], (∃ t ∈ N, t.IsSwap) → N = ⊤) ∧
    -- (c) true
    (∀ n : ℕ, closure (Set.range (fun g : Perm (Fin n) => g ^ 2)) = alternatingGroup (Fin n)) ∧
    -- (d) false
    (zpowers (swap (0 : Fin 4) 1) ≤ Kgp ∧ Nat.card (zpowers (swap (0 : Fin 4) 1)) = 2 ∧
      Nat.card Kgp = 4 ∧ (zpowers (swap (0 : Fin 4) 1)).relIndex Kgp = 2 ∧
      (∀ g, g ∈ Kgp ⊓ alternatingGroup (Fin 4) ↔ g = 1 ∨ g = swap 0 1 * swap 2 3) ∧
      zpowers (swap (0 : Fin 4) 1) ≠ Kgp ⊓ alternatingGroup (Fin 4)) ∧
    -- (e) false
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 30) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn t
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsq : t * t = 1 := swap_mul_self _ _
    have hsign : sign t = -1 := sign_swap h01
    have ht1 : t ≠ 1 := fun e => h01 (swap_eq_one_iff.1 e)
    have hord : orderOf t = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by rw [pow_two, hsq]) ht1
    refine ⟨?_, by rw [Nat.card_zpowers, hord], hsign, fun h => ?_⟩
    · ext g
      rw [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hg
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
        rw [← zpow_mod_orderOf, hord]
        rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    · have := mem_alternatingGroup.1 (h (mem_zpowers t))
      rw [hsign] at this
      exact absurd this (by decide)
  · rintro n N _ ⟨t, ht, x, y, hxy, rfl⟩
    rw [eq_top_iff, ← closure_isSwap, closure_le]
    rintro s ⟨a, b, hab, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_swap hxy hab)
    rw [← hg]
    exact (inferInstance : N.Normal).conj_mem _ ht g
  · intro n
    apply le_antisymm
    · rw [closure_le]
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, mem_alternatingGroup, map_pow]
      exact Int.units_sq _
    · rw [← closure_three_cycles_eq_alternating, closure_le]
      intro σ hσ
      have h3 : σ ^ 3 = 1 := by
        rw [← (show σ.IsThreeCycle from hσ).orderOf]; exact pow_orderOf_eq_one σ
      refine subset_closure ⟨σ ^ 2, ?_⟩
      change (σ ^ 2) ^ 2 = σ
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
  · have hle : zpowers (swap (0 : Fin 4) 1) ≤ Kgp := by
      rw [zpowers_le]
      exact show swap (0 : Fin 4) 1 ∈ Kset by decide
    have h2 : Nat.card (zpowers (swap (0 : Fin 4) 1)) = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    have h4 : Nat.card Kgp = 4 := by rw [Nat.card_eq_fintype_card]; decide
    refine ⟨hle, h2, h4, ?_, ?_, ?_⟩
    · have h := ((zpowers (swap (0 : Fin 4) 1)).subgroupOf Kgp).card_mul_index
      rw [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, h2, h4] at h
      change ((zpowers (swap (0 : Fin 4) 1)).subgroupOf Kgp).index = 2
      omega
    · intro g
      rw [mem_inf, mem_alternatingGroup]
      change g ∈ Kset ∧ sign g = 1 ↔ _
      revert g
      decide
    · intro h
      have := h ▸ mem_zpowers (swap (0 : Fin 4) 1)
      have := mem_alternatingGroup.1 this.2
      exact absurd this (by decide)
  · rintro ⟨H, hH⟩
    apply no_index_two H
    have h := H.card_mul_index
    rw [hH, altcard 5 le_rfl] at h
    norm_num at h
    omega

end Arche.Lessons.Sol.L3.B30
