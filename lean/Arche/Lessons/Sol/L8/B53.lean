import Mathlib

/-!
Certificates for worked solutions on the technique "check on generators" (exercises 10 to 16) and
"check well-definedness" (exercise 01).
-/

namespace Arche.Lessons.Sol.L8.B53

open Subgroup Equiv
open scoped commutatorElement

/-! ### Exercise 10 -/

/-- The commutation formulas for a central commutator. -/
theorem central_formulas {G : Type*} [Group G] (a b : G) (ha : Commute ⁅a, b⁆ a)
    (hb : Commute ⁅a, b⁆ b) :
    (a * b) ^ 2 = ⁅a, b⁆⁻¹ * a ^ 2 * b ^ 2 ∧ b ^ 2 * a = ⁅a, b⁆ ^ (-2 : ℤ) * a * b ^ 2 ∧
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅a, b⁆ ^ (-3 : ℤ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = ⁅a, b⁆ := ⟨_, rfl⟩
  rw [← hc] at ha hb ⊢
  have hab : a * b = c * (b * a) := by rw [hc, commutatorElement_def]; group
  have hba : b * a = c⁻¹ * (a * b) := by rw [hab]; group
  have hia : Commute c⁻¹ a := ha.inv_left
  have hib : Commute c⁻¹ b := hb.inv_left
  have h2 : (a * b) ^ 2 = c⁻¹ * a ^ 2 * b ^ 2 := by
    calc (a * b) ^ 2 = a * (b * a) * b := by simp only [pow_two, mul_assoc]
      _ = (a * c⁻¹) * (a * b) * b := by rw [hba]; simp only [mul_assoc]
      _ = (c⁻¹ * a) * (a * b) * b := by rw [hia.eq]
      _ = c⁻¹ * a ^ 2 * b ^ 2 := by simp only [pow_two, mul_assoc]
  have h3 : b ^ 2 * a = c⁻¹ * c⁻¹ * a * b ^ 2 := by
    calc b ^ 2 * a = b * (b * a) := by simp only [pow_two, mul_assoc]
      _ = (b * c⁻¹) * (a * b) := by rw [hba]; simp only [mul_assoc]
      _ = c⁻¹ * (b * a) * b := by rw [← hib.eq]; simp only [mul_assoc]
      _ = c⁻¹ * c⁻¹ * a * b ^ 2 := by rw [hba]; simp only [pow_two, mul_assoc]
  have e2 : c ^ (-2 : ℤ) = c⁻¹ * c⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv_rev]
  refine ⟨h2, by rw [e2]; exact h3, ?_⟩
  have hcomm : Commute (c ^ (-3 : ℤ)) (a ^ 3 * b ^ 3) :=
    ((ha.pow_right 3).mul_right (hb.pow_right 3)).zpow_left _
  have e3 : c ^ (-3 : ℤ) = c⁻¹ * (c⁻¹ * c⁻¹) := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, pow_two,
      mul_inv_rev, mul_inv_rev]
  rw [← hcomm.eq]
  have hcc : Commute (c⁻¹ * c⁻¹) (a ^ 2) := (hia.mul_left hia).pow_right 2
  calc (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := pow_succ _ _
    _ = c⁻¹ * a ^ 2 * (b ^ 2 * a) * b := by rw [h2]; simp only [mul_assoc]
    _ = c⁻¹ * (a ^ 2 * (c⁻¹ * c⁻¹)) * a * b ^ 2 * b := by rw [h3]; simp only [mul_assoc]
    _ = c ^ (-3 : ℤ) * (a ^ 3 * b ^ 3) := by
      rw [← hcc.eq, e3, pow_succ a 2, pow_succ b 2]; simp only [mul_assoc]

/-- The integer Heisenberg group, as triples. -/
@[ext] structure Heis where
  x : ℤ
  y : ℤ
  z : ℤ

instance : Mul Heis := ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun p => ⟨-p.x, -p.y, p.x * p.y - p.z⟩⟩

theorem Heis.mul_def (p q : Heis) :
    p * q = ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩ := rfl
theorem Heis.one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
theorem Heis.inv_def (p : Heis) : p⁻¹ = ⟨-p.x, -p.y, p.x * p.y - p.z⟩ := rfl

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun p q r => by ext <;> simp [Heis.mul_def] <;> ring)
    (fun p => by ext <;> simp [Heis.mul_def, Heis.one_def])
    (fun p => by ext <;> simp [Heis.mul_def, Heis.inv_def, Heis.one_def])

theorem Heis.central_zpow (k : ℤ) : (⟨0, 0, 1⟩ : Heis) ^ k = ⟨0, 0, k⟩ := by
  let f : Multiplicative ℤ →* Heis :=
    { toFun := fun n => ⟨0, 0, n.toAdd⟩
      map_one' := rfl
      map_mul' := fun m n => by ext <;> simp [Heis.mul_def] }
  have := map_zpow f (Multiplicative.ofAdd 1) k
  rw [← ofAdd_zsmul] at this
  simpa [f] using this.symm

/-- x.tech.check-on-generators.10.solution -/
theorem ex10 :
    (∀ (G : Type) [Group G] (a b : G), Commute ⁅a, b⁆ a → Commute ⁅a, b⁆ b →
      (a * b) ^ 2 = ⁅a, b⁆⁻¹ * a ^ 2 * b ^ 2 ∧ b ^ 2 * a = ⁅a, b⁆ ^ (-2 : ℤ) * a * b ^ 2 ∧
        (a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅a, b⁆ ^ (-3 : ℤ)) ∧
    (∀ k : ℤ, (∀ (G : Type) [Group G] (a b : G), Commute ⁅a, b⁆ a → Commute ⁅a, b⁆ b →
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅a, b⁆ ^ k) ↔ k = -3) ∧
    (∀ (G : Type) [Group G] (a b : G) (m k : ℤ), Commute ⁅a, b⁆ a → Commute ⁅a, b⁆ b →
      ⁅a, b⁆ ^ m = 1 → k ≡ -3 [ZMOD m] → (a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅a, b⁆ ^ k) := by
  refine ⟨fun G _ a b ha hb => central_formulas a b ha hb, fun k => ⟨fun h => ?_, ?_⟩, ?_⟩
  · let a : Heis := ⟨1, 0, 0⟩
    let b : Heis := ⟨0, 1, 0⟩
    have hc : ⁅a, b⁆ = ⟨0, 0, 1⟩ := by
      ext <;> simp [a, b, commutatorElement_def, Heis.mul_def, Heis.inv_def]
    have ha : Commute ⁅a, b⁆ a := by
      rw [hc]; change _ * _ = _ * _; ext <;> simp [a, Heis.mul_def]
    have hb : Commute ⁅a, b⁆ b := by
      rw [hc]; change _ * _ = _ * _; ext <;> simp [b, Heis.mul_def]
    have := congrArg Heis.z (h Heis a b ha hb)
    rw [hc, Heis.central_zpow] at this
    simp [a, b, pow_succ, Heis.mul_def, Heis.one_def] at this
    omega
  · rintro rfl G _ a b ha hb
    exact (central_formulas a b ha hb).2.2
  · intro G _ a b m k ha hb hm hk
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hk
    have : ⁅a, b⁆ ^ k = ⁅a, b⁆ ^ (-3 : ℤ) := by
      rw [show (-3 : ℤ) = k + m * t by omega, zpow_add, zpow_mul, hm, one_zpow, mul_one]
    rw [this]
    exact (central_formulas a b ha hb).2.2

/-! ### Exercise 11 -/

inductive Letter | A | B | Bi
  deriving DecidableEq

def Alt (x y : Letter) : Prop := (x = .A ↔ y ≠ .A)

def val {G : Type*} [Group G] (a b : G) : Letter → G
  | .A => a
  | .B => b
  | .Bi => b⁻¹

/-- x.tech.check-on-generators.11.solution -/
theorem ex11 {G : Type*} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 3 = 1)
    (hgen : closure {a, b} = ⊤) (g : G) :
    (∃ w : List Letter, w.IsChain Alt ∧ (w.map (val a b)).prod = g) ∧
    (∀ w : List Letter, (w.map (val a b)).prod = g →
      (∀ v : List Letter, (v.map (val a b)).prod = g → w.length ≤ v.length) → w.IsChain Alt) := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact ha)
  have hbb : b * b = b⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ]; exact hb)
  have hbb' : b⁻¹ * b⁻¹ = b := by rw [← mul_inv_rev, hbb, inv_inv]
  have key : ∀ x y : Letter, ¬ Alt x y →
      ∃ r : List Letter, r.length ≤ 1 ∧ (r.map (val a b)).prod = val a b x * val a b y := by
    intro x y h
    cases x <;> cases y <;> simp [Alt] at h
    · exact ⟨[], by simp, by simp [val, ← pow_two, ha]⟩
    · exact ⟨[.Bi], by simp, by simp [val, hbb]⟩
    · exact ⟨[], by simp, by simp [val]⟩
    · exact ⟨[], by simp, by simp [val]⟩
    · exact ⟨[.B], by simp, by simp [val, hbb']⟩
  have short : ∀ w : List Letter, ¬ w.IsChain Alt →
      ∃ v : List Letter, v.length < w.length ∧ (v.map (val a b)).prod = (w.map (val a b)).prod := by
    intro w
    induction w with
    | nil => simp
    | cons x t ih =>
      intro h
      cases t with
      | nil => simp at h
      | cons y s =>
        rw [List.isChain_cons_cons, not_and_or] at h
        rcases h with h | h
        · obtain ⟨r, hr, hp⟩ := key x y h
          refine ⟨r ++ s, ?_, ?_⟩
          · simp; omega
          · simp [hp, mul_assoc]
        · obtain ⟨v, hv, hp⟩ := ih h
          refine ⟨x :: v, by simpa using hv, ?_⟩
          rw [List.map_cons, List.prod_cons, hp]
          simp
  have minimal : ∀ w : List Letter, (w.map (val a b)).prod = g →
      (∀ v : List Letter, (v.map (val a b)).prod = g → w.length ≤ v.length) → w.IsChain Alt := by
    intro w hw hmin
    by_contra h
    obtain ⟨v, hv, hp⟩ := short w h
    exact absurd (hmin v (hp.trans hw)) (by omega)
  refine ⟨?_, minimal⟩
  have ex : ∀ z : G, ∃ w : List Letter, (w.map (val a b)).prod = z := by
    intro z
    have hfin : ∀ x : G, x ^ 3 = 1 ∨ x ^ 2 = 1 → IsOfFinOrder x := fun x h =>
      h.elim (fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, h⟩)
        (fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, h⟩)
    have hg : z ∈ Submonoid.closure ({a, b} : Set G) := by
      rw [← closure_toSubmonoid_of_isOfFinOrder, hgen]
      · exact mem_top z
      · rintro x (rfl | rfl)
        · exact hfin _ (Or.inr ha)
        · exact hfin _ (Or.inl hb)
    clear minimal
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨[.A], by simp [val]⟩
      · exact ⟨[.B], by simp [val]⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u ++ v, by simp [hu, hv]⟩
  classical
  have exlen : ∃ n, ∃ w : List Letter, w.length = n ∧ (w.map (val a b)).prod = g :=
    let ⟨w, hw⟩ := ex g; ⟨_, w, rfl, hw⟩
  obtain ⟨w, hl, hw⟩ := Nat.find_spec exlen
  refine ⟨w, minimal w hw (fun v hv => ?_), hw⟩
  rw [hl]; exact Nat.find_min' exlen ⟨v, rfl, hv⟩

/-! ### Exercise 12 -/

theorem abelian_case {G : Type*} [Group G] (hc : ∀ x y : G, x * y = y * x) (S : Set G)
    (hS : closure S = ⊤) (α : G ≃* G) (h : ∀ s ∈ S, α s = s⁻¹) (g : G) : α g = g⁻¹ := by
  have hg : g ∈ closure S := hS ▸ mem_top g
  induction hg using closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, mul_inv_rev, hc]
  | inv x _ hx => rw [map_inv, hx]

theorem comm_of_card_lt_six (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (x y : G) :
    x * y = y * x := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → x * y = y * x := by
    intro p hp hG
    have := Fact.mk hp
    have := isCyclic_of_prime_card hG
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm x y
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two h2
  · exact cyc 3 Nat.prime_three h3
  · have := Fact.mk Nat.prime_two
    let _ := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h4]; rfl)
    exact mul_comm x y
  · exact cyc 5 Nat.prime_five h5

/-- x.tech.check-on-generators.12.solution -/
theorem ex12 :
    (closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) = ⊤ ∧
      (∀ s ∈ ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))),
        (MulEquiv.refl (Perm (Fin 3))) s = s⁻¹) ∧
      ∃ g : Perm (Fin 3), (MulEquiv.refl (Perm (Fin 3))) g ≠ g⁻¹) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G), closure S = ⊤ → ∀ α : G ≃* G,
      (∀ s ∈ S, α s = s⁻¹) → ∀ g : G, α g = g⁻¹) ∧
    (∀ (G : Type) [Group G], (∀ x y : G, x * y = y * x) → ∀ S : Set G, closure S = ⊤ →
      ∀ α : G ≃* G, (∀ s ∈ S, α s = s⁻¹) → ∀ g : G, α g = g⁻¹) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ S : Set G, closure S = ⊤ →
      ∀ α : G ≃* G, (∀ s ∈ S, α s = s⁻¹) → ∀ g : G, α g = g⁻¹) ∧
    Nat.card (Perm (Fin 3)) = 6 := by
  have wit : closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) = ⊤ ∧
      (∀ s ∈ ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))),
        (MulEquiv.refl (Perm (Fin 3))) s = s⁻¹) ∧
      ∃ g : Perm (Fin 3), (MulEquiv.refl (Perm (Fin 3))) g ≠ g⁻¹ := by
    refine ⟨?_, ?_, ⟨swap 0 1 * swap 1 2, by decide⟩⟩
    · rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
      intro σ hσ
      have h1 : swap 0 1 ∈ closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
        subset_closure (by simp)
      have h2 : swap 1 2 ∈ closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
        subset_closure (by simp)
      have h3 : ∀ x y : Fin 3, x ≠ y →
          swap x y = swap 0 1 ∨ swap x y = swap 1 2 ∨ swap x y = swap 0 1 * swap 1 2 * swap 0 1 := by
        decide
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      rcases h3 x y hxy with h | h | h <;> rw [h]
      · exact h1
      · exact h2
      · exact mul_mem (mul_mem h1 h2) h1
    · rintro s (rfl | rfl) <;> simp [swap_inv]
  refine ⟨wit, fun h => ?_, fun G _ hc S hS α hα g => abelian_case hc S hS α hα g,
    fun G _ _ hG S hS α hα g => abelian_case (comm_of_card_lt_six G hG) S hS α hα g, ?_⟩
  · obtain ⟨h1, h2, g, hg⟩ := wit
    exact hg (h _ _ h1 _ h2 g)
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl

/-! ### Exercise 13 -/

def f4 (x : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) :=
  if x = Multiplicative.ofAdd 3 then 1 else x

theorem small_no_witness (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 3) (S : Set G)
    (hS : closure S = ⊤) (f : G → G) (h1 : f 1 = 1)
    (hf : ∀ s ∈ S, ∀ t ∈ S, f (s * t) = f s * f t) (x y : G) : f (x * y) = f x * f y := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases this with hc | hc | hc
  · have := (Nat.card_eq_one_iff_unique.1 hc).1
    exact Subsingleton.elim _ _
  · have two : ∀ u v : G, u ≠ 1 → v ≠ 1 → u = v := by
      intro u v hu hv
      obtain ⟨w, _, hw⟩ := (Nat.card_eq_two_iff' (1 : G)).1 hc
      exact (hw u hu).trans (hw v hv).symm
    have sq : ∀ u : G, u * u = 1 := fun u => by
      rw [← pow_two, ← hc]; exact pow_card_eq_one'
    by_cases hx : x = 1
    · simp [hx, h1]
    by_cases hy : y = 1
    · simp [hy, h1]
    rw [two y x hy hx, sq, h1, sq]
  · have := Fact.mk Nat.prime_three
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, a ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have : closure S = ⊥ := closure_eq_bot_iff.2 (fun x hx => hcon x hx)
      rw [hS] at this
      exact top_ne_bot this
    have pow3 : ∀ u : G, u ^ 3 = 1 := fun u => by rw [← hc]; exact pow_card_eq_one'
    have hf2 : f (a ^ 2) = f a ^ 2 := by rw [pow_two, pow_two]; exact hf a haS a haS
    have hpow : ∀ n : ℕ, f (a ^ n) = f a ^ n := by
      intro n
      have red : ∀ u : G, u ^ n = u ^ (n % 3) := fun u => pow_eq_pow_mod n (pow3 u)
      rw [red a, red (f a)]
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h]
      · simp [h1]
      · simp
      · exact hf2
    have gen : ∀ u : G, ∃ n : ℕ, a ^ n = u := fun u => by
      have := mem_powers_of_prime_card (G := G) (p := 3) hc (g' := u) ha
      exact Submonoid.mem_powers_iff _ _ |>.1 this
    obtain ⟨m, rfl⟩ := gen x
    obtain ⟨n, rfl⟩ := gen y
    rw [← pow_add, hpow, hpow, hpow, pow_add]

theorem one_variable (G : Type*) [Group G] [Finite G] (S : Set G) (hS : closure S = ⊤)
    (f : G → G) (h1 : f 1 = 1) (hf : ∀ s ∈ S, ∀ x, f (s * x) = f s * f x) (g x : G) :
    f (g * x) = f g * f x := by
  let H : Submonoid G :=
    { carrier := {g | ∀ x, f (g * x) = f g * f x}
      one_mem' := fun x => by simp [h1]
      mul_mem' := fun {g h} hg hh x => by
        rw [mul_assoc, hg, hh, hg h, mul_assoc] }
  have : g ∈ Submonoid.closure S := by
    rw [← closure_toSubmonoid_of_isOfFinOrder (fun x _ => isOfFinOrder_of_finite x), hS]
    exact mem_top g
  exact (Submonoid.closure_le (S := H)).2 (fun s hs => hf s hs) this x

/-- x.tech.check-on-generators.13.solution -/
theorem ex13 :
    let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    (Subgroup.closure {a} = ⊤ ∧ f4 1 = 1 ∧ f4 a = a ∧ f4 (a ^ 2) = a ^ 2 ∧ f4 (a ^ 3) = 1 ∧
      (∀ s ∈ ({a} : Set _), ∀ t ∈ ({a} : Set _), f4 (s * t) = f4 s * f4 t) ∧
      f4 (a * a ^ 2) ≠ f4 a * f4 (a ^ 2)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ S : Set G, closure S = ⊤ →
      ∀ f : G → G, f 1 = 1 → (∀ s ∈ S, ∀ t ∈ S, f (s * t) = f s * f t) →
      ∀ x y, f (x * y) = f x * f y) ∧
    (∀ (G : Type) [Group G] [Finite G] (S : Set G), closure S = ⊤ → ∀ f : G → G, f 1 = 1 →
      (∀ s ∈ S, ∀ x, f (s * x) = f s * f x) → ∀ g x, f (g * x) = f g * f x) := by
  intro a
  refine ⟨⟨?_, by decide, by decide, by decide, by decide, ?_, by decide⟩,
    fun G _ _ h S hS f h1 hf x y => small_no_witness G h S hS f h1 hf x y,
    fun G _ _ S hS f h1 hf g x => one_variable G S hS f h1 hf g x⟩
  · rw [eq_top_iff]
    intro x _
    have : ∀ y : Multiplicative (ZMod 4), y = 1 ∨ y = a ∨ y = a * a ∨ y = a * a * a := by
      decide
    have h : a ∈ Subgroup.closure {a} := Subgroup.subset_closure rfl
    rcases this x with e | e | e | e <;> rw [e]
    · exact one_mem _
    · exact h
    · exact mul_mem h h
    · exact mul_mem (mul_mem h h) h
  · rintro s rfl t rfl
    decide

/-! ### Exercise 14 -/

theorem card_closure_pair {n : ℕ} (g h : Perm (Fin n)) (g' h' : Fin n → Fin n)
    (hg : ∀ x, g x = g' x) (hh : ∀ x, h x = h' x) (words : List (List Bool))
    (codes : List (List (Fin n)))
    (hcodes : codes = words.map (fun w => w.foldr (fun b l => l.map (bif b then g' else h'))
      (List.finRange n)))
    (hnd : codes.Nodup) (h1 : List.finRange n ∈ codes)
    (hcl : ∀ c ∈ codes, ∀ b : Bool, c.map (bif b then g' else h') ∈ codes) :
    Nat.card (closure {g, h}) = words.length := by
  let code : Perm (Fin n) → List (Fin n) := fun σ => (List.finRange n).map σ
  have inj : Function.Injective code := fun σ τ e =>
    Equiv.ext fun x => List.map_inj_left.1 e x (List.mem_finRange x)
  let act : Bool → Perm (Fin n) := fun b => bif b then g else h
  have hact : ∀ b, (act b : Fin n → Fin n) = bif b then g' else h' := by
    intro b; cases b <;> funext x
    · exact hh x
    · exact hg x
  have step : ∀ (b) (σ : Perm (Fin n)), code (act b * σ) = (code σ).map (bif b then g' else h') := by
    intro b σ
    simp only [code, List.map_map, ← hact]
    rfl
  have mem_act : ∀ b, act b ∈ closure {g, h} := fun b => by
    cases b
    · exact subset_closure (by simp [act])
    · exact subset_closure (by simp [act])
  have words_code : ∀ w : List Bool, code ((w.map act).prod) =
      w.foldr (fun b l => l.map (bif b then g' else h')) (List.finRange n) := by
    intro w
    induction w with
    | nil => simp [code]
    | cons b w ih => rw [List.map_cons, List.prod_cons, step, ih]; rfl
  have fwd : ∀ σ ∈ closure {g, h}, code σ ∈ codes := by
    intro σ hσ
    have : σ ∈ Submonoid.closure ({g, h} : Set (Perm (Fin n))) := by
      rw [← closure_toSubmonoid_of_isOfFinOrder (fun x _ => isOfFinOrder_of_finite x)]
      exact hσ
    induction this using Submonoid.closure_induction_left with
    | one => simpa [code] using h1
    | mul_left x hx y _ ih =>
      obtain ⟨b, rfl⟩ : ∃ b, x = act b := by
        rcases hx with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      have hy : y ∈ closure {g, h} := by
        rw [← mem_toSubmonoid,
          closure_toSubmonoid_of_isOfFinOrder (fun x _ => isOfFinOrder_of_finite x)]
        assumption
      rw [step]; exact hcl _ (ih hy) b
  have img : (closure {g, h} : Set (Perm (Fin n))).image code = {c | c ∈ codes} := by
    ext c
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact fwd σ hσ
    · intro hc
      change c ∈ codes at hc
      rw [hcodes, List.mem_map] at hc
      obtain ⟨w, _, rfl⟩ := hc
      refine ⟨(w.map act).prod, list_prod_mem (fun x hx => ?_), words_code w⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
      exact mem_act b
  have : words.length = codes.length := by rw [hcodes, List.length_map]
  rw [this, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset, List.coe_toFinset, ← img,
    Set.ncard_image_of_injective _ inj]
  rfl

/-- 8 words. -/
def w43 : List (List Bool) :=
  [[], [true], [false], [true,true], [false,true], [true,false], [true,true,true], [false,true,true]]
/-- 72 words. -/
def w63 : List (List Bool) :=
  [[], [true], [false], [true,true], [false,true], [true,false], [true,true,true], [false,true,true], [true,false,true], [true,true,false], [false,true,false], [true,true,true,true], [false,true,true,true], [true,false,true,true], [true,true,false,true], [false,true,false,true], [true,true,true,false], [false,true,true,false], [true,false,true,false], [true,true,true,true,true], [false,true,true,true,true], [true,false,true,true,true], [true,true,false,true,true], [false,true,false,true,true], [true,true,true,false,true], [false,true,true,false,true], [true,false,true,false,true], [true,true,true,true,false], [false,true,true,true,false], [true,false,true,true,false], [true,true,false,true,false], [false,true,false,true,false], [false,true,true,true,true,true], [true,false,true,true,true,true], [true,true,false,true,true,true], [false,true,false,true,true,true], [true,true,true,false,true,true], [false,true,true,false,true,true], [true,false,true,false,true,true], [true,true,true,true,false,true], [false,true,true,true,false,true], [true,false,true,true,false,true], [true,true,false,true,false,true], [false,true,false,true,false,true], [false,true,true,true,true,false], [true,false,true,true,true,false], [true,true,true,false,true,false], [true,false,true,true,true,true,true], [true,true,false,true,true,true,true], [true,true,true,false,true,true,true], [false,true,true,false,true,true,true], [true,false,true,false,true,true,true], [true,true,true,true,false,true,true], [false,true,true,true,false,true,true], [true,false,true,true,false,true,true], [false,true,false,true,false,true,true], [true,true,true,false,true,false,true], [true,true,false,true,true,true,false], [false,true,false,true,true,true,false], [false,true,true,true,false,true,false], [true,true,false,true,true,true,true,true], [true,true,true,false,true,true,true,true], [false,true,true,false,true,true,true,true], [true,true,true,true,false,true,true,true], [false,true,true,true,false,true,true,true], [true,false,true,true,false,true,true,true], [false,true,false,true,false,true,true,true], [false,true,true,true,false,true,false,true], [true,false,true,false,true,true,true,false], [false,true,true,false,true,true,true,true,true], [true,true,true,true,false,true,true,true,true], [true,false,true,true,false,true,true,true,true]]
/-- 24 words. -/
def w64 : List (List Bool) :=
  [[], [true], [false], [true,true], [false,true], [true,false], [true,true,true], [false,true,true], [true,false,true], [true,true,false], [false,true,false], [true,true,true,true], [false,true,true,true], [true,false,true,true], [true,true,false,true], [false,true,false,true], [false,true,true,false], [true,false,true,false], [true,true,true,true,true], [false,true,true,true,true], [true,false,true,true,true], [false,true,false,true,true], [false,true,true,false,true], [false,true,false,true,true,true]]
/-- 72 words. -/
def w65 : List (List Bool) :=
  [[], [true], [false], [true,true], [false,true], [true,false], [true,true,true], [false,true,true], [true,false,true], [true,true,false], [false,true,false], [true,true,true,true], [false,true,true,true], [true,false,true,true], [true,true,false,true], [false,true,false,true], [true,true,true,false], [false,true,true,false], [true,false,true,false], [true,true,true,true,true], [false,true,true,true,true], [true,false,true,true,true], [true,true,false,true,true], [false,true,false,true,true], [true,true,true,false,true], [false,true,true,false,true], [true,false,true,false,true], [true,true,true,true,false], [false,true,true,true,false], [true,false,true,true,false], [true,true,false,true,false], [false,true,false,true,false], [false,true,true,true,true,true], [true,false,true,true,true,true], [true,true,false,true,true,true], [false,true,false,true,true,true], [true,true,true,false,true,true], [false,true,true,false,true,true], [true,false,true,false,true,true], [true,true,true,true,false,true], [false,true,true,true,false,true], [true,false,true,true,false,true], [true,true,false,true,false,true], [false,true,false,true,false,true], [false,true,true,true,true,false], [true,false,true,true,true,false], [true,true,true,false,true,false], [true,false,true,true,true,true,true], [true,true,false,true,true,true,true], [true,true,true,false,true,true,true], [false,true,true,false,true,true,true], [true,false,true,false,true,true,true], [true,true,true,true,false,true,true], [false,true,true,true,false,true,true], [true,false,true,true,false,true,true], [false,true,false,true,false,true,true], [true,true,true,false,true,false,true], [true,true,false,true,true,true,false], [false,true,false,true,true,true,false], [false,true,true,true,false,true,false], [true,true,false,true,true,true,true,true], [true,true,true,false,true,true,true,true], [false,true,true,false,true,true,true,true], [true,true,true,true,false,true,true,true], [false,true,true,true,false,true,true,true], [true,false,true,true,false,true,true,true], [false,true,false,true,false,true,true,true], [false,true,true,true,false,true,false,true], [true,false,true,false,true,true,true,false], [false,true,true,false,true,true,true,true,true], [true,true,true,true,false,true,true,true,true], [true,false,true,true,false,true,true,true,true]]

def rot (n : ℕ) [NeZero n] (x : Fin n) : Fin n := x + 1
def sw {n : ℕ} (a b x : Fin n) : Fin n := if x = a then b else if x = b then a else x

theorem card_G {n : ℕ} [NeZero n] (m : Fin n) (words : List (List Bool))
    (codes : List (List (Fin n)))
    (hcodes : codes = words.map (fun w => w.foldr (fun b l => l.map (bif b then rot n else sw 0 m))
      (List.finRange n)))
    (hnd : codes.Nodup) (h1 : List.finRange n ∈ codes)
    (hcl : ∀ c ∈ codes, ∀ b : Bool, c.map (bif b then rot n else sw 0 m) ∈ codes) :
    Nat.card (closure {finRotate n, swap 0 m}) = words.length := by
  refine card_closure_pair _ _ (rot n) (sw 0 m) (fun x => ?_) (fun x => ?_) words codes hcodes
    hnd h1 hcl
  · exact finRotate_apply x
  · exact swap_apply_def _ _ _

theorem card43 : Nat.card (closure {finRotate 4, swap (0 : Fin 4) 2}) = 8 :=
  card_G (2 : Fin 4) w43 _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem card63 : Nat.card (closure {finRotate 6, swap (0 : Fin 6) 2}) = 72 :=
  card_G (2 : Fin 6) w63 _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem card64 : Nat.card (closure {finRotate 6, swap (0 : Fin 6) 3}) = 24 :=
  card_G (3 : Fin 6) w64 _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem card65 : Nat.card (closure {finRotate 6, swap (0 : Fin 6) 4}) = 72 :=
  card_G (4 : Fin 6) w65 _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The permutations carrying the partition into residue classes mod `d` to itself. -/
def stab (n d : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i j : Fin n, (σ i).val % d = (σ j).val % d ↔ i.val % d = j.val % d}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ i j => (hσ (τ i) (τ j)).trans (hτ i j)
  inv_mem' := fun {σ} hσ i j => by
    have := hσ (σ⁻¹ i) (σ⁻¹ j)
    simpa using this.symm

theorem card_stab (q d : ℕ) (hq : 0 < q) :
    Nat.card (stab (q * d) d) = q.factorial ^ d * d.factorial := by
  let e : Fin q × Fin d ≃ Fin (q * d) := finProdFinEquiv
  have he : ∀ x, (e x).val % d = x.2.val := by
    intro x
    simp [e, finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
  let τ : (Fin d → Perm (Fin q)) × Perm (Fin d) → Perm (Fin q × Fin d) := fun p =>
    (prodComm (Fin q) (Fin d)).trans
      ((Equiv.prodShear p.2 p.1).trans (prodComm (Fin d) (Fin q)))
  have τ_apply : ∀ p a b, τ p (a, b) = (p.1 b a, p.2 b) := fun p a b => rfl
  have mem : ∀ p, e.permCongr (τ p) ∈ stab (q * d) d := by
    intro p i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    simp only [permCongr_apply, symm_apply_apply, he]
    simp [τ_apply, ← Fin.ext_iff]
  let F : (Fin d → Perm (Fin q)) × Perm (Fin d) → stab (q * d) d := fun p => ⟨_, mem p⟩
  have bij : Function.Bijective F := by
    constructor
    · intro p p' h
      have h' : τ p = τ p' := e.permCongr.injective (Subtype.ext_iff.1 h)
      have h'' : ∀ a b, p.1 b a = p'.1 b a ∧ p.2 b = p'.2 b := fun a b => by
        have := congrArg (fun σ : Perm (Fin q × Fin d) => σ (a, b)) h'
        simpa [τ_apply] using this
      refine Prod.ext (funext fun b => Equiv.ext fun a => (h'' a b).1)
        (Equiv.ext fun b => (h'' ⟨0, hq⟩ b).2)
    · rintro ⟨σ, hσ⟩
      let ρ : Perm (Fin q × Fin d) := e.symm.permCongr σ
      have hρ : ∀ x y : Fin q × Fin d, (ρ x).2 = (ρ y).2 ↔ x.2 = y.2 := by
        intro x y
        have key : ∀ x, (ρ x).2.val = (σ (e x)).val % d := fun x => by
          have : e (ρ x) = σ (e x) := by simp [ρ]
          rw [← this, he]
        rw [Fin.ext_iff, Fin.ext_iff, key, key, hσ, he, he]
      let π₀ : Fin d → Fin d := fun b => (ρ (⟨0, hq⟩, b)).2
      have π_inj : Function.Injective π₀ := fun b b' h => (hρ _ _).1 h
      let π : Perm (Fin d) := Equiv.ofBijective π₀ (Finite.injective_iff_bijective.1 π_inj)
      have snd : ∀ a b, (ρ (a, b)).2 = π b := fun a b => (hρ (a, b) (⟨0, hq⟩, b)).2 rfl
      have g_inj : ∀ b, Function.Injective (fun a => (ρ (a, b)).1) := by
        intro b a a' h
        have : ρ (a, b) = ρ (a', b) := Prod.ext h (by rw [snd, snd])
        exact (Prod.ext_iff.1 (ρ.injective this)).1
      let g : Fin d → Perm (Fin q) := fun b =>
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (g_inj b))
      refine ⟨(g, π), Subtype.ext ?_⟩
      have : τ (g, π) = ρ := by
        ext1 ⟨a, b⟩
        rw [τ_apply]
        exact Prod.ext rfl (snd a b).symm
      change e.permCongr (τ (g, π)) = σ
      rw [this]
      ext1 x
      simp [ρ]
  rw [← Nat.card_eq_of_bijective F bij, Nat.card_prod, Nat.card_pi]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem rot_val {n : ℕ} [NeZero n] (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem proper_case (n : ℕ) [NeZero n] (hn : 3 ≤ n) (m : Fin n) (hm : 1 ≤ m.val)
    (d : ℕ) (hd : d = Nat.gcd m.val n) (h1 : 1 < d) :
    (∀ i, (finRotate n i).val % d = (i.val + 1) % d) ∧
    (∀ i, (swap 0 m i).val % d = i.val % d) ∧
    closure {finRotate n, swap 0 m} ≤ stab n d ∧
    swap (0 : Fin n) 1 ∉ stab n d ∧
    closure {finRotate n, swap 0 m} ≠ ⊤ := by
  have hdn : d ∣ n := hd ▸ Nat.gcd_dvd_right _ _
  have hdm : d ∣ m.val := hd ▸ Nat.gcd_dvd_left _ _
  have hdle : d ≤ m.val := Nat.le_of_dvd (by omega) hdm
  have hrot : ∀ i, (finRotate n i).val % d = (i.val + 1) % d := fun i => by
    rw [rot_val, Nat.mod_mod_of_dvd _ hdn]
  have h0 : (0 : Fin n).val = 0 := rfl
  have hsw : ∀ i, (swap 0 m i).val % d = i.val % d := by
    intro i
    have hm0 : m.val % d = 0 := Nat.mod_eq_zero_of_dvd hdm
    rw [swap_apply_def]
    split_ifs with a b
    · rw [a, hm0]; simp
    · rw [b, hm0]; simp
    · rfl
  have hle : closure {finRotate n, swap 0 m} ≤ stab n d := by
    rw [closure_le]
    rintro σ (rfl | rfl) i j
    · rw [hrot, hrot]
      exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩
    · rw [hsw, hsw]
  have hnot : swap (0 : Fin n) 1 ∉ stab n d := by
    intro h
    have hdlt : d < n := by have := m.isLt; omega
    have h1v : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have := h 0 ⟨d, hdlt⟩
    rw [swap_apply_left] at this
    have e : swap (0 : Fin n) 1 ⟨d, hdlt⟩ = ⟨d, hdlt⟩ := by
      refine swap_apply_of_ne_of_ne ?_ ?_
      · intro c; have := congrArg Fin.val c; simp at this; omega
      · intro c; have := congrArg Fin.val c; rw [h1v] at this; simp at this; omega
    rw [e, h1v] at this
    simp [Nat.mod_eq_of_lt h1] at this
  exact ⟨hrot, hsw, hle, hnot, fun h => hnot (hle (h ▸ mem_top _))⟩

open Fin.CommRing in
theorem full_case (n : ℕ) [NeZero n] (hn : 3 ≤ n) (m : Fin n) (hco : Nat.Coprime m.val n) :
    (∀ x, ((finRotate n) ^ m.val) x = x + m) ∧
    (∃ σ : Perm (Fin n), σ * finRotate n ^ m.val * σ⁻¹ = finRotate n ∧
      σ * swap 0 m * σ⁻¹ = swap 0 1) ∧
    closure {finRotate n, swap 0 1} = ⊤ ∧
    closure {finRotate n ^ m.val, swap 0 m} = ⊤ ∧
    closure {finRotate n, swap 0 m} = ⊤ := by
  have hpow : ∀ (k : ℕ) (x : Fin n), ((finRotate n) ^ k) x = x + (k : Fin n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]
  have hmm : ((m.val : ℕ) : Fin n) = m := Fin.cast_val_eq_self m
  have hm' : ∀ x, ((finRotate n) ^ m.val) x = x + m := fun x => by rw [hpow, hmm]
  have inj : Function.Injective (fun j : Fin n => (⟨j.val * m.val % n, Nat.mod_lt _ j.pos⟩ :
      Fin n)) := by
    intro a b h
    have h' : a.val * m.val ≡ b.val * m.val [MOD n] := Fin.mk.inj_iff.1 h
    have := Nat.ModEq.cancel_right_of_coprime (c := m.val) hco.symm h'
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this a.isLt b.isLt)
  let τ : Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  have τv : ∀ j, (τ j).val = j.val * m.val % n := fun j => rfl
  have h0 : (0 : Fin n).val = 0 := rfl
  have h1v : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have τ0 : τ 0 = 0 := Fin.ext (by rw [τv, h0]; simp)
  have τ1 : τ 1 = m := Fin.ext (by rw [τv, h1v, one_mul]; exact Nat.mod_eq_of_lt m.isLt)
  have τs : ∀ j, τ (finRotate n j) = τ j + m := by
    intro j
    apply Fin.ext
    rw [Fin.val_add, τv, τv, rot_val, Nat.mod_mul_mod, Nat.mod_add_mod, add_mul, one_mul]
  have conj1 : τ⁻¹ * finRotate n ^ m.val * τ⁻¹⁻¹ = finRotate n := by
    ext1 j
    rw [inv_inv, Perm.mul_apply, Perm.mul_apply, hm', ← τs, Perm.inv_def, symm_apply_apply]
  have conj2 : τ⁻¹ * swap 0 m * τ⁻¹⁻¹ = swap 0 1 := by
    rw [← swap_apply_apply]
    congr 1 <;> rw [Perm.inv_eq_iff_eq]
    · exact τ0.symm
    · exact τ1.symm
  have gen : closure {finRotate n, swap 0 1} = ⊤ := by
    have h := Perm.closure_cycle_adjacent_swap (σ := finRotate n)
      (isCycle_finRotate_of_le (by omega)) (supportFinset_finRotate_of_le (by omega)) 0
    rwa [show finRotate n 0 = 1 by rw [finRotate_apply, zero_add]] at h
  have gen2 : closure {finRotate n ^ m.val, swap 0 m} = ⊤ := by
    have hmap : (closure {finRotate n ^ m.val, swap 0 m}).map
        (MulAut.conj τ⁻¹).toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure, Set.image_pair]
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
      rw [conj1, conj2, gen]
    rw [eq_top_iff]
    intro x _
    have : MulAut.conj τ⁻¹ x ∈ (closure {finRotate n ^ m.val, swap 0 m}).map
        (MulAut.conj τ⁻¹).toMonoidHom := hmap ▸ mem_top _
    obtain ⟨y, hy, e⟩ := this
    exact (MulAut.conj τ⁻¹).injective e ▸ hy
  refine ⟨hm', ⟨τ⁻¹, conj1, conj2⟩, gen, gen2, ?_⟩
  rw [eq_top_iff, ← gen2, closure_le]
  rintro x (rfl | rfl)
  · exact pow_mem (subset_closure (by simp)) _
  · exact subset_closure (by simp)

/-- x.tech.check-on-generators.14.solution -/
theorem ex14 :
    (∀ (n k : ℕ) [NeZero n], 3 ≤ n → (hk2 : 2 ≤ k) → (hk : k ≤ n) →
      let m : Fin n := ⟨k - 1, by omega⟩
      (closure {finRotate n, swap 0 m} = ⊤ ↔ Nat.gcd (k - 1) n = 1) ∧
      (Nat.gcd (k - 1) n = 1 →
        (∀ x, ((finRotate n) ^ (k - 1)) x = x + m) ∧
        (∃ σ : Perm (Fin n), σ * finRotate n ^ (k - 1) * σ⁻¹ = finRotate n ∧
          σ * swap 0 m * σ⁻¹ = swap 0 1) ∧
        closure {finRotate n ^ (k - 1), swap 0 m} = ⊤) ∧
      (1 < Nat.gcd (k - 1) n →
        closure {finRotate n, swap 0 m} ≤ stab n (Nat.gcd (k - 1) n) ∧
        swap (0 : Fin n) 1 ∉ stab n (Nat.gcd (k - 1) n))) ∧
    (∀ q d : ℕ, 0 < q → Nat.card (stab (q * d) d) = q.factorial ^ d * d.factorial) ∧
    (closure {finRotate 4, swap (0 : Fin 4) 1} = ⊤ ∧
      closure {finRotate 4, swap (0 : Fin 4) 3} = ⊤ ∧
      Nat.card (closure {finRotate 4, swap (0 : Fin 4) 2}) = 8 ∧
      closure {finRotate 4, swap (0 : Fin 4) 2} = stab 4 2) ∧
    (closure {finRotate 6, swap (0 : Fin 6) 1} = ⊤ ∧
      closure {finRotate 6, swap (0 : Fin 6) 5} = ⊤ ∧
      Nat.card (closure {finRotate 6, swap (0 : Fin 6) 2}) = 72 ∧
      Nat.card (closure {finRotate 6, swap (0 : Fin 6) 3}) = 24 ∧
      Nat.card (closure {finRotate 6, swap (0 : Fin 6) 4}) = 72 ∧
      closure {finRotate 6, swap (0 : Fin 6) 2} = stab 6 2 ∧
      closure {finRotate 6, swap (0 : Fin 6) 4} = stab 6 2 ∧
      closure {finRotate 6, swap (0 : Fin 6) 3} ≤ stab 6 3 ∧
      (closure {finRotate 6, swap (0 : Fin 6) 3}).relIndex (stab 6 3) = 2) := by
  have s42 : Nat.card (stab 4 2) = 8 := card_stab 2 2 (by norm_num)
  have s62 : Nat.card (stab 6 2) = 72 := card_stab 3 2 (by norm_num)
  have s63 : Nat.card (stab 6 3) = 48 := card_stab 2 3 (by norm_num)
  have l43 := (proper_case 4 (by norm_num) 2 (by decide) 2 (by decide) (by norm_num)).2.2.1
  have l63 := (proper_case 6 (by norm_num) 2 (by decide) 2 (by decide) (by norm_num)).2.2.1
  have l64 := (proper_case 6 (by norm_num) 3 (by decide) 3 (by decide) (by norm_num)).2.2.1
  have l65 := (proper_case 6 (by norm_num) 4 (by decide) 2 (by decide) (by norm_num)).2.2.1
  refine ⟨?_, card_stab, ⟨?_, ?_, card43, ?_⟩,
    ⟨?_, ?_, card63, card64, card65, ?_, ?_, l64, ?_⟩⟩
  · intro n k _ hn hk2 hk m
    have hm : 1 ≤ m.val := by simp [m]; omega
    have pos : 0 < Nat.gcd (k - 1) n := Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨⟨fun h => ?_, fun h => (full_case n hn m h).2.2.2.2⟩, fun h => ?_, fun h => ?_⟩
    · by_contra hne
      exact (proper_case n hn m hm _ rfl (show 1 < Nat.gcd (k - 1) n by omega)).2.2.2.2 h
    · have f := full_case n hn m h
      exact ⟨f.1, f.2.1, f.2.2.2.1⟩
    · have p := proper_case n hn m hm _ rfl h
      exact ⟨p.2.2.1, p.2.2.2.1⟩
  · exact (full_case 4 (by norm_num) 1 (by decide)).2.2.2.2
  · exact (full_case 4 (by norm_num) 3 (by decide)).2.2.2.2
  · exact eq_of_le_of_card_ge l43 (by rw [s42, card43])
  · exact (full_case 6 (by norm_num) 1 (by decide)).2.2.2.2
  · exact (full_case 6 (by norm_num) 5 (by decide)).2.2.2.2
  · exact eq_of_le_of_card_ge l63 (by rw [s62, card63])
  · exact eq_of_le_of_card_ge l65 (by rw [s62, card65])
  · have := relIndex_mul_relIndex ⊥ _ _ (bot_le (a := closure {finRotate 6, swap (0 : Fin 6) 3}))
      l64
    rw [relIndex_bot_left, relIndex_bot_left, card64, s63] at this
    omega

/-! ### Exercise 15 -/

/-- x.tech.check-on-generators.15.solution -/
theorem ex15 :
    (∀ (G : Type) [Group G] (a b : G), closure {a, b} = ⊤ →
      let K := closure (Set.range fun k : ℤ => b ^ k * a * b ^ (-k))
      normalClosure {a} = K ∧ K.Normal ∧ a ∈ K ∧ K.map (MulAut.conj b).toMonoidHom = K) ∧
    (let a : Perm ℤ := swap 0 1
      let b : Perm ℤ := Equiv.addRight 1
      let f : FreeGroup (Fin 2) →* Perm ℤ := FreeGroup.lift ![a, b]
      let x : FreeGroup (Fin 2) := FreeGroup.of 0
      let y : FreeGroup (Fin 2) := FreeGroup.of 1
      let Kp := closure (Set.range fun k : ℕ => y ^ k * x * (y ^ k)⁻¹)
      Kp < normalClosure {x} ∧ Kp.map (MulAut.conj y).toMonoidHom ≤ Kp ∧
        y ∉ normalizer (Kp : Set (FreeGroup (Fin 2)))) := by
  constructor
  · intro G _ a b hgen K
    have haK : a ∈ K := subset_closure ⟨0, by simp⟩
    have himg : (MulAut.conj b).toMonoidHom '' (Set.range fun k : ℤ => b ^ k * a * b ^ (-k))
        = Set.range fun k : ℤ => b ^ k * a * b ^ (-k) := by
      have key : ∀ k : ℤ, (MulAut.conj b).toMonoidHom (b ^ k * a * b ^ (-k))
          = b ^ (k + 1) * a * b ^ (-(k + 1)) := by
        intro k
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
        group
      ext z
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k + 1, (key k).symm⟩
      · rintro ⟨k, rfl⟩
        refine ⟨_, ⟨k - 1, rfl⟩, ?_⟩
        rw [key, sub_add_cancel]
    have hmap : K.map (MulAut.conj b).toMonoidHom = K := by
      simp only [K, MonoidHom.map_closure, himg]
    have hb : b ∈ normalizer (K : Set G) := by
      rw [mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have : MulAut.conj b h ∈ K.map (MulAut.conj b).toMonoidHom := ⟨h, hh, rfl⟩
        rwa [hmap] at this
      · intro hh
        have : b * h * b⁻¹ ∈ K.map (MulAut.conj b).toMonoidHom := hmap.symm ▸ hh
        obtain ⟨y, hy, e⟩ := this
        have : y = h := (MulAut.conj b).injective e
        exact this ▸ hy
    have htop : normalizer (K : Set G) = ⊤ := by
      rw [eq_top_iff, ← hgen, closure_le]
      rintro x (rfl | rfl)
      · exact le_normalizer haK
      · exact hb
    have hK : K.Normal := normalizer_eq_top_iff.1 htop
    refine ⟨le_antisymm (normalClosure_le_normal (by simpa using haK)) ?_, hK, haK, hmap⟩
    rw [closure_le]
    rintro _ ⟨k, rfl⟩
    have ha : a ∈ normalClosure {a} := subset_normalClosure rfl
    have := (normalClosure_normal (s := {a})).conj_mem a ha (b ^ k)
    rwa [← zpow_neg] at this
  · intro a b f x y Kp
    have hfx : f x = a := by simp [f, x]
    have hfy : f y = b := by simp [f, y]
    have hle : Kp ≤ normalClosure {x} := by
      rw [closure_le]
      rintro _ ⟨k, rfl⟩
      have hx : x ∈ normalClosure {x} := subset_normalClosure rfl
      exact (normalClosure_normal (s := {x})).conj_mem x hx (y ^ k)
    have hbn : ∀ (k : ℕ) (z : ℤ), (b ^ k) z = z + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro z
        rw [pow_succ', Perm.mul_apply, ih]
        simp [b, add_assoc]
    have fix : ∀ w ∈ Kp, ∀ z : ℤ, z < 0 → f w z = z := by
      have : Kp ≤ (fixingSubgroup (Perm ℤ) {z : ℤ | z < 0}).comap f := by
        rw [closure_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, mem_comap, mem_fixingSubgroup_iff]
        intro z hz
        have hz' : z < 0 := hz
        rw [map_mul, map_mul, map_inv, map_pow, hfx, hfy, Perm.smul_def, Perm.mul_apply,
          Perm.mul_apply]
        have e : a ((b ^ k)⁻¹ z) = (b ^ k)⁻¹ z := by
          have h1 : (b ^ k)⁻¹ z = z - k := by
            rw [Perm.inv_eq_iff_eq, hbn]; omega
          rw [h1]
          exact swap_apply_of_ne_of_ne (by omega) (by omega)
        rw [e, Perm.inv_def, apply_symm_apply]
      intro w hw z hz
      exact (mem_fixingSubgroup_iff _).1 (this hw) z hz
    have out : y⁻¹ * x * y ∉ Kp := by
      intro h
      have := fix _ h (-1) (by norm_num)
      rw [map_mul, map_mul, map_inv, hfx, hfy, Perm.mul_apply, Perm.mul_apply] at this
      have e1 : b (-1) = 0 := by simp [b]
      have e2 : a 0 = 1 := swap_apply_left _ _
      have e3 : b⁻¹ 1 = 0 := by rw [Perm.inv_eq_iff_eq]; simp [b]
      rw [e1, e2, e3] at this
      omega
    have inN : y⁻¹ * x * y ∈ normalClosure {x} := by
      have hx : x ∈ normalClosure {x} := subset_normalClosure rfl
      have := (normalClosure_normal (s := {x})).conj_mem x hx y⁻¹
      rwa [inv_inv] at this
    have hmap : Kp.map (MulAut.conj y).toMonoidHom ≤ Kp := by
      simp only [Kp, MonoidHom.map_closure]
      rw [closure_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine subset_closure ⟨k + 1, ?_⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
        pow_succ', mul_inv_rev, mul_assoc]
    refine ⟨lt_of_le_of_ne hle (fun h => out (h ▸ inN)), hmap, fun h => out ?_⟩
    have hx : x ∈ Kp := subset_closure ⟨0, by simp⟩
    refine (mem_normalizer_iff.1 h _).2 ?_
    have : y * (y⁻¹ * x * y) * y⁻¹ = x := by group
    rwa [this]

/-! ### Exercise 16 -/

/-- x.tech.check-on-generators.16.solution -/
theorem ex16 {G : Type*} [Group G] (H : Subgroup G) :
    let C : Subgroup G := ⨅ g : G, H.map (MulAut.conj g).toMonoidHom
    let J : Subgroup G := closure (⋃ N ∈ {N : Subgroup G | N.Normal ∧ N ≤ H}, (N : Set G))
    (C.Normal ∧ C ≤ H ∧ ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ C) ∧
    (J.Normal ∧ J ≤ H ∧ ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ J) ∧
    C = J ∧ C = H.normalCore := by
  intro C J
  have memC : ∀ z, z ∈ C ↔ ∀ g : G, g⁻¹ * z * g ∈ H := by
    intro z
    simp only [C, mem_iInf]
    refine forall_congr' fun g => ?_
    rw [mem_map_equiv, MulAut.conj_symm_apply]
  have hC : C = H.normalCore := by
    ext z
    rw [memC]
    constructor
    · intro h g
      have := h g⁻¹
      rwa [inv_inv] at this
    · intro h g
      have := h g⁻¹
      rwa [inv_inv] at this
  have maxC : ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ C := fun N hN hle => by
    rw [hC]; exact normal_le_normalCore.2 hle
  have nC : C.Normal ∧ C ≤ H := by
    rw [hC]; exact ⟨inferInstance, normalCore_le H⟩
  have maxJ : ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ J := fun N hN hle z hz =>
    subset_closure (Set.mem_biUnion (x := N) ⟨hN, hle⟩ hz)
  have JC : J = C := by
    refine le_antisymm ?_ (maxJ C nC.1 nC.2)
    rw [closure_le]
    exact Set.iUnion₂_subset fun N hN => maxC N hN.1 hN.2
  exact ⟨⟨nC.1, nC.2, maxC⟩, ⟨JC ▸ nC.1, JC ▸ nC.2, maxJ⟩, JC.symm, hC⟩

/-! ### Well-definedness, exercise 01 -/

abbrev D4 := DihedralGroup 4
open DihedralGroup

def H2 : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ x y : D4, (x = 1 ∨ x = r 2) → (y = 1 ∨ y = r 2) → (x * y = 1 ∨ x * y = r 2) := by
      decide
    exact fun {x y} => this x y
  inv_mem' := by
    have : ∀ x : D4, (x = 1 ∨ x = r 2) → (x⁻¹ = 1 ∨ x⁻¹ = r 2) := by decide
    exact fun {x} => this x

def Hs : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ x y : D4, (x = 1 ∨ x = sr 0) → (y = 1 ∨ y = sr 0) → (x * y = 1 ∨ x * y = sr 0) := by
      decide
    exact fun {x y} => this x y
  inv_mem' := by
    have : ∀ x : D4, (x = 1 ∨ x = sr 0) → (x⁻¹ = 1 ∨ x⁻¹ = sr 0) := by decide
    exact fun {x} => this x

/-- x.tech.check-well-definedness.01.solution -/
theorem wd01 :
    ((∀ x : D4, r 2 * x = x * r 2) ∧ (H2 : Set D4) = {1, r 2} ∧
      (∀ a a' b b' : D4, (a : D4 ⧸ H2) = a' → (b : D4 ⧸ H2) = b' →
        ((a * b : D4) : D4 ⧸ H2) = (a' * b' : D4)) ∧
      (∃ _ : Group (D4 ⧸ H2), ∀ a b : D4, (a : D4 ⧸ H2) * b = (a * b : D4)) ∧
      Nat.card (D4 ⧸ H2) = 4) ∧
    ((Hs : Set D4) = {1, sr 0} ∧
      ((r 1 : D4) : D4 ⧸ Hs) = (r 1 * sr 0 : D4) ∧
      r 1 * r 1 = (r 2 : D4) ∧ r 1 * sr 0 * r 1 = ((sr 0 : D4)) ∧
      ((r 2 : D4) : D4 ⧸ Hs) ≠ ((sr 0 : D4)) ∧
      (¬ ∃ op : D4 ⧸ Hs → D4 ⧸ Hs → D4 ⧸ Hs, ∀ a b : D4, op a b = (a * b : D4)) ∧
      ¬ ∃ _ : Group (D4 ⧸ Hs), ∀ a b : D4, (a : D4 ⧸ Hs) * b = (a * b : D4)) := by
  have central : ∀ x : D4, r 2 * x = x * r 2 := by decide
  have mem2 : ∀ x : D4, x ∈ H2 ↔ x = 1 ∨ x = r 2 := fun _ => Iff.rfl
  have mems : ∀ x : D4, x ∈ Hs ↔ x = 1 ∨ x = sr 0 := fun _ => Iff.rfl
  have : H2.Normal := ⟨fun n hn g => by
    rcases (mem2 n).1 hn with rfl | rfl
    · simp [one_mem]
    · rw [← central, mul_inv_cancel_right]; exact hn⟩
  have r1 : ((r 1 : D4) : D4 ⧸ Hs) = (r 1 * sr 0 : D4) := by
    rw [QuotientGroup.eq, inv_mul_cancel_left, mems]; exact Or.inr rfl
  have p1 : r 1 * r 1 = (r 2 : D4) := by decide
  have p2 : r 1 * sr 0 * r 1 = ((sr 0 : D4)) := by decide
  have ne : ((r 2 : D4) : D4 ⧸ Hs) ≠ ((sr 0 : D4)) := by
    rw [Ne, QuotientGroup.eq, mems]; decide
  have noop : ¬ ∃ op : D4 ⧸ Hs → D4 ⧸ Hs → D4 ⧸ Hs, ∀ a b : D4, op a b = (a * b : D4) := by
    rintro ⟨op, h⟩
    have h1 := h (r 1) (r 1)
    have h2 := h (r 1 * sr 0) (r 1)
    rw [← r1, h1, p1, p2] at h2
    exact ne h2
  refine ⟨⟨central, ?_, ?_, ?_, ?_⟩, ?_, r1, p1, p2, ne, noop, ?_⟩
  · ext x; exact mem2 x
  · intro a a' b b' ha hb
    change (a : D4 ⧸ H2) * (b : D4 ⧸ H2) = (a' : D4 ⧸ H2) * (b' : D4 ⧸ H2)
    rw [ha, hb]
  · exact ⟨inferInstance, fun a b => rfl⟩
  · have h := card_eq_card_quotient_mul_card_subgroup H2
    have h2 : Nat.card H2 = 2 := by
      have : Nat.card H2 = Nat.card ({1, r 2} : Finset D4) :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [mem2])
      rw [this, Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    rw [h2, DihedralGroup.nat_card] at h
    omega
  · ext x; exact mems x
  · rintro ⟨inst, h⟩
    exact noop ⟨fun x y => x * y, h⟩

end Arche.Lessons.Sol.L8.B53
