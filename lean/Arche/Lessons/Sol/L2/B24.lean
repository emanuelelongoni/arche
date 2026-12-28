import Mathlib

/-! Worked solutions of exercises on modular lattices and on order isomorphisms. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L2.B24

open Subgroup Equiv

universe u

/-! ### Small facts on subgroups -/

private lemma eq_of_le_card {G : Type u} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K)
    (hc : Nat.card K ≤ Nat.card H) : H = K :=
  Subgroup.eq_of_le_of_card_ge h hc

private lemma inf_prime {G : Type u} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {H K : Subgroup G}
    (hH : Nat.card H = p) (hK : Nat.card K = p) (hne : H ≠ K) : H ⊓ K = ⊥ := by
  have hd : Nat.card (H ⊓ K : Subgroup G) ∣ p := hH ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact Subgroup.eq_bot_of_card_eq _ h
  · exfalso
    have h1 : H ⊓ K = H := eq_of_le_card inf_le_left (by rw [h, hH])
    have h2 : H ⊓ K = K := eq_of_le_card inf_le_right (by rw [h, hK])
    exact hne (h1.symm.trans h2)

private lemma sup_prime {G : Type u} [Group G] [Finite G] {p n : ℕ} {H K : Subgroup G}
    (hn : Nat.card G = n) (harith : ∀ d ∈ n.divisors, p ∣ d → d ≠ p → d = n)
    (hH : Nat.card H = p) (hK : Nat.card K = p) (hne : H ≠ K) : H ⊔ K = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [hn]
  refine harith _ ?_ ?_ ?_
  · rw [Nat.mem_divisors, ← hn]
    exact ⟨Subgroup.card_subgroup_dvd_card _, Nat.card_pos.ne'⟩
  · exact hH ▸ Subgroup.card_dvd_of_le le_sup_left
  · intro h
    have h1 : H = H ⊔ K := eq_of_le_card le_sup_left (by rw [h, hH])
    have h2 : K ≤ H := h1 ▸ le_sup_right
    exact hne (eq_of_le_card h2 (by rw [hH, hK])).symm

/-! ### Modular lattices, exercise 15 -/

/-- Five elements forming a copy of `M₃`. -/
def IsM3 {L : Type u} [Lattice L] (o a b c i : L) : Prop :=
  [o, a, b, c, i].Nodup ∧ a ⊓ b = o ∧ a ⊓ c = o ∧ b ⊓ c = o ∧ a ⊔ b = i ∧ a ⊔ c = i ∧ b ⊔ c = i

/-- Five elements forming a copy of `N₅`, with `a < c`. -/
def IsN5 {L : Type u} [Lattice L] (o a c b i : L) : Prop :=
  [o, a, c, b, i].Nodup ∧ a < c ∧ a ⊓ b = o ∧ c ⊓ b = o ∧ a ⊔ b = i ∧ c ⊔ b = i

private lemma m3_of_prime {G : Type u} [Group G] [Finite G] {p n : ℕ} (hp : p.Prime)
    (hn : Nat.card G = n) (harith : ∀ d ∈ n.divisors, p ∣ d → d ≠ p → d = n) (hpn : p < n)
    {H K J : Subgroup G} (hH : Nat.card H = p) (hK : Nat.card K = p) (hJ : Nat.card J = p)
    (h1 : H ≠ K) (h2 : H ≠ J) (h3 : K ≠ J) : IsM3 ⊥ H K J ⊤ := by
  have hp1 := hp.one_lt
  have hb : Nat.card (⊥ : Subgroup G) = 1 := Subgroup.card_bot
  have ht : Nat.card (⊤ : Subgroup G) = n := by rw [Subgroup.card_top, hn]
  have nb : ∀ X : Subgroup G, Nat.card X = p → ⊥ ≠ X ∧ X ≠ ⊤ := by
    intro X hX
    constructor
    · intro h; rw [← h, hb] at hX; omega
    · intro h; rw [h, ht] at hX; omega
  have bt : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h; rw [h, ht] at hb; omega
  refine ⟨?_, inf_prime hp hH hK h1, inf_prime hp hH hJ h2, inf_prime hp hK hJ h3,
    sup_prime hn harith hH hK h1, sup_prime hn harith hH hJ h2, sup_prime hn harith hK hJ h3⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨(nb H hH).1, (nb K hK).1, (nb J hJ).1, bt⟩, ⟨h1, h2, (nb H hH).2⟩,
    ⟨h3, (nb K hK).2⟩, (nb J hJ).2⟩

abbrev C33 := Multiplicative (ZMod 3 × ZMod 3)
abbrev S3 := Perm (Fin 3)

private lemma card_C33 : Nat.card C33 = 9 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma ord3 (g : C33) (hg : g ≠ 1) : Nat.card (zpowers g) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime ?_ hg
  revert g; decide

private def gen : Fin 4 → C33 := ![.ofAdd (1, 0), .ofAdd (0, 1), .ofAdd (1, 1), .ofAdd (1, 2)]

private lemma gen_cases : ∀ g : C33, g ≠ 1 → ∃ i, g = gen i ∨ g = (gen i) ^ 2 := by
  unfold gen; decide

private lemma gen_ne : ∀ i, gen i ≠ 1 := by unfold gen; decide

private lemma gen_sep : ∀ i j : Fin 4, gen i = 1 ∨ gen i = gen j ∨ gen i = gen j ^ 2 → i = j := by
  unfold gen; decide

private lemma mem_zp3 (g x : C33) (h : x ∈ zpowers g) : x = 1 ∨ x = g ∨ x = g ^ 2 := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
  have h3 : g ^ (3 : ℤ) = 1 := by
    have : ∀ y : C33, y ^ 3 = 1 := by decide
    exact_mod_cast this g
  have : g ^ k = g ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
    rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with e | e | e
  · left; rw [this, e, zpow_zero]
  · right; left; rw [this, e, zpow_one]
  · right; right; rw [this, e]; rfl

private lemma sub3 (H : Subgroup C33) (hH : Nat.card H = 3) : ∃ i, H = zpowers (gen i) := by
  have : H ≠ ⊥ := by
    rintro rfl; rw [Subgroup.card_bot] at hH; omega
  obtain ⟨⟨g, hg⟩, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp this)
  have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
  have hz : zpowers g = H := eq_of_le_card (zpowers_le.mpr hg) (by rw [hH, ord3 g hg1'])
  obtain ⟨i, hi⟩ := gen_cases g hg1'
  refine ⟨i, (eq_of_le_card (zpowers_le.mpr ?_) (by rw [ord3 _ (gen_ne i), hH])).symm⟩
  have hmem : g ∈ H := hg
  rcases hi with h | h
  · exact h ▸ hmem
  · have h4 : ∀ y : C33, (y ^ 2) ^ 2 = y := by decide
    have : g ^ 2 = gen i := by rw [h, h4]
    exact this ▸ pow_mem hmem 2

private lemma count3 : {H : Subgroup C33 | Nat.card H = 3}.ncard = 4 := by
  have e : {H : Subgroup C33 | Nat.card H = 3} = Set.range (fun i => zpowers (gen i)) := by
    ext H
    constructor
    · intro h; obtain ⟨i, hi⟩ := sub3 H h; exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩; exact ord3 _ (gen_ne i)
  have inj : Function.Injective (fun i => zpowers (gen i)) := by
    intro i j h
    have h' : zpowers (gen i) = zpowers (gen j) := h
    exact gen_sep i j (mem_zp3 _ _ (h' ▸ mem_zpowers (gen i)))
  rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_swap (a b : Fin 3) (h : a ≠ b) : Nat.card (zpowers (swap a b : S3)) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime ?_ ?_
  · rw [pow_two, swap_mul_self]
  · intro e
    exact h (swap_eq_one_iff.mp e)

private lemma zp_ne {G : Type u} [Group G] (s t : G) (ht : t ∉ zpowers s) :
    zpowers s ≠ zpowers t := fun h => ht (h ▸ mem_zpowers t)

private lemma mem_zp2 {G : Type u} [Group G] {t x : G} (ht : t * t = 1) :
    x ∈ zpowers t ↔ x = 1 ∨ x = t := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
    have h2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht]
    have : t ^ k = t ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
      rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · left; rw [this, e, zpow_zero]
    · right; rw [this, e, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

private def T0 : Subgroup S3 := zpowers (swap 0 1)
private def T1 : Subgroup S3 := zpowers (swap 0 2)
private def T2 : Subgroup S3 := zpowers (swap 1 2)

private lemma cT0 : Nat.card T0 = 2 := card_swap 0 1 (by decide)
private lemma cT1 : Nat.card T1 = 2 := card_swap 0 2 (by decide)
private lemma cT2 : Nat.card T2 = 2 := card_swap 1 2 (by decide)

private lemma ne01 : T0 ≠ T1 := zp_ne _ _ (by rw [mem_zp2 (swap_mul_self _ _)]; decide)
private lemma ne02 : T0 ≠ T2 := zp_ne _ _ (by rw [mem_zp2 (swap_mul_self _ _)]; decide)
private lemma ne12 : T1 ≠ T2 := zp_ne _ _ (by rw [mem_zp2 (swap_mul_self _ _)]; decide)

private lemma ar6 : ∀ d ∈ Nat.divisors 6, 2 ∣ d → d ≠ 2 → d = 6 := by decide
private lemma ar9 : ∀ d ∈ Nat.divisors 9, 3 ∣ d → d ≠ 3 → d = 9 := by decide

private def p1 : Setoid (Fin 3) := Setoid.ker ![0, 0, 1]
private def p2 : Setoid (Fin 3) := Setoid.ker ![0, 1, 0]
private def p3 : Setoid (Fin 3) := Setoid.ker ![1, 0, 0]

private def q1 : Setoid (Fin 4) := Setoid.ker ![0, 0, 1, 2]
private def q2 : Setoid (Fin 4) := Setoid.ker ![0, 0, 1, 1]
private def q3 : Setoid (Fin 4) := Setoid.ker ![0, 1, 0, 1]
private def r1 : Setoid (Fin 4) := Setoid.ker ![0, 0, 1, 2]
private def r2 : Setoid (Fin 4) := Setoid.ker ![0, 1, 0, 2]
private def r3 : Setoid (Fin 4) := Setoid.ker ![1, 0, 0, 2]
private def r4 : Setoid (Fin 4) := Setoid.ker ![0, 0, 0, 1]

private lemma inf_ker {n : ℕ} (f g h : Fin n → ℕ)
    (H : ∀ x y, (f x = f y ∧ g x = g y) ↔ h x = h y) :
    Setoid.ker f ⊓ Setoid.ker g = Setoid.ker h :=
  Setoid.ext fun x y => H x y

private lemma bot_ker {n : ℕ} (f g : Fin n → ℕ) (H : ∀ x y, f x = f y → g x = g y → x = y) :
    Setoid.ker f ⊓ Setoid.ker g = ⊥ := by
  refine le_antisymm (fun x y h => ?_) bot_le
  exact H x y h.1 h.2

private lemma sup_link {n : ℕ} (s t : Setoid (Fin (n+1)))
    (h : ∀ x, (s ⊔ t) x 0) : s ⊔ t = ⊤ := by
  refine le_antisymm le_top (fun x y _ => ?_)
  exact (s ⊔ t).trans' (h x) ((s ⊔ t).symm' (h y))

private lemma L {n : ℕ} {s t : Setoid (Fin n)} {x y : Fin n} (h : s x y) : (s ⊔ t) x y :=
  (le_sup_left : s ≤ s ⊔ t) h
private lemma R {n : ℕ} {s t : Setoid (Fin n)} {x y : Fin n} (h : t x y) : (s ⊔ t) x y :=
  (le_sup_right : t ≤ s ⊔ t) h

private lemma tr {n : ℕ} {s : Setoid (Fin n)} {x y z : Fin n} (h : s x y) (k : s y z) : s x z :=
  s.trans' h k

private lemma j12 : p1 ⊔ p2 = ⊤ := by
  refine sup_link _ _ (fun x => ?_)
  fin_cases x
  · exact (p1 ⊔ p2).refl' _
  · exact L (show p1 1 0 from rfl)
  · exact R (show p2 2 0 from rfl)

private lemma j13 : p1 ⊔ p3 = ⊤ := by
  refine sup_link _ _ (fun x => ?_)
  fin_cases x
  · exact (p1 ⊔ p3).refl' _
  · exact L (show p1 1 0 from rfl)
  · exact tr (R (show p3 2 1 from rfl)) (L (show p1 1 0 from rfl))

private lemma j23 : p2 ⊔ p3 = ⊤ := by
  refine sup_link _ _ (fun x => ?_)
  fin_cases x
  · exact (p2 ⊔ p3).refl' _
  · exact tr (R (show p3 1 2 from rfl)) (L (show p2 2 0 from rfl))
  · exact L (show p2 2 0 from rfl)

private lemma five (s : Setoid (Fin 3)) : s = ⊥ ∨ s = p1 ∨ s = p2 ∨ s = p3 ∨ s = ⊤ := by
  have key : ∀ t : Setoid (Fin 3), (s 0 1 ↔ t 0 1) → (s 0 2 ↔ t 0 2) → (s 1 2 ↔ t 1 2) → s = t := by
    intro t a b c
    have sy : ∀ (u : Setoid (Fin 3)) x y, u x y ↔ u y x := fun u x y => ⟨u.symm', u.symm'⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      first
      | exact iff_of_true (s.refl' _) (t.refl' _)
      | exact a | exact b | exact c
      | exact (sy s _ _).trans (a.trans (sy t _ _))
      | exact (sy s _ _).trans (b.trans (sy t _ _))
      | exact (sy s _ _).trans (c.trans (sy t _ _))
  have nb : ∀ x y : Fin 3, x ≠ y → ¬ (⊥ : Setoid (Fin 3)) x y := fun x y h e => h e
  have tt : ∀ x y : Fin 3, (⊤ : Setoid (Fin 3)) x y := fun x y => trivial
  by_cases a : s 0 1 <;> by_cases b : s 0 2 <;> by_cases c : s 1 2
  · right; right; right; right
    exact key ⊤ (iff_of_true a (tt _ _)) (iff_of_true b (tt _ _)) (iff_of_true c (tt _ _))
  · exact absurd (s.trans' (s.symm' a) b) c
  · exact absurd (s.trans' a c) b
  · right; left
    refine key p1 (iff_of_true a ?_) (iff_of_false b ?_) (iff_of_false c ?_) <;>
      first | exact rfl | (intro h; exact absurd (Setoid.ker_def.mp h) (by decide))
  · exact absurd (s.trans' b (s.symm' c)) a
  · right; right; left
    refine key p2 (iff_of_false a ?_) (iff_of_true b ?_) (iff_of_false c ?_) <;>
      first | exact rfl | (intro h; exact absurd (Setoid.ker_def.mp h) (by decide))
  · right; right; right; left
    refine key p3 (iff_of_false a ?_) (iff_of_false b ?_) (iff_of_true c ?_) <;>
      first | exact rfl | (intro h; exact absurd (Setoid.ker_def.mp h) (by decide))
  · left
    exact key ⊥ (iff_of_false a (nb _ _ (by decide))) (iff_of_false b (nb _ _ (by decide)))
      (iff_of_false c (nb _ _ (by decide)))

private lemma nd5 {α : Type u} (f : Fin 5 → α) (h : ∀ i j, i < j → f i ≠ f j) :
    [f 0, f 1, f 2, f 3, f 4].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 0 4 (by decide)⟩,
    ⟨h 1 2 (by decide), h 1 3 (by decide), h 1 4 (by decide)⟩,
    ⟨h 2 3 (by decide), h 2 4 (by decide)⟩, h 3 4 (by decide)⟩

private lemma nd_setoid {n : ℕ} {a b c d e : Setoid (Fin n)}
    (w : ∀ i j : Fin 5, i < j → ∃ x y, ¬ ((![a, b, c, d, e] i) x y ↔ (![a, b, c, d, e] j) x y)) :
    [a, b, c, d, e].Nodup := by
  have := nd5 (![a, b, c, d, e]) (fun i j h e => by
    obtain ⟨x, y, hxy⟩ := w i j h
    exact hxy (by rw [e]))
  simpa using this

private lemma m3_three : IsM3 (⊥ : Setoid (Fin 3)) p1 p2 p3 ⊤ := by
  have i12 : p1 ⊓ p2 = ⊥ := bot_ker _ _ (by decide)
  have i13 : p1 ⊓ p3 = ⊥ := bot_ker _ _ (by decide)
  have i23 : p2 ⊓ p3 = ⊥ := bot_ker _ _ (by decide)
  refine ⟨?_, i12, i13, i23, j12, j13, j23⟩
  refine nd_setoid (fun i j h => ?_)
  have key : ∀ i j : Fin 5, i < j → ∃ x y : Fin 3,
      ¬ ((![fun x y : Fin 3 => decide (x = y), fun x y => decide ((![0,0,1] : Fin 3 → ℕ) x = ![0,0,1] y),
          fun x y => decide ((![0,1,0] : Fin 3 → ℕ) x = ![0,1,0] y),
          fun x y => decide ((![1,0,0] : Fin 3 → ℕ) x = ![1,0,0] y), fun _ _ => true] i) x y =
        (![fun x y : Fin 3 => decide (x = y), fun x y => decide ((![0,0,1] : Fin 3 → ℕ) x = ![0,0,1] y),
          fun x y => decide ((![0,1,0] : Fin 3 → ℕ) x = ![0,1,0] y),
          fun x y => decide ((![1,0,0] : Fin 3 → ℕ) x = ![1,0,0] y), fun _ _ => true] j) x y) := by
    decide
  obtain ⟨x, y, hxy⟩ := key i j h
  refine ⟨x, y, fun e => hxy ?_⟩
  have rep : ∀ (k : Fin 5) (x y : Fin 3), (![(⊥ : Setoid (Fin 3)), p1, p2, p3, ⊤] k) x y ↔
      (![fun x y : Fin 3 => decide (x = y), fun x y => decide ((![0,0,1] : Fin 3 → ℕ) x = ![0,0,1] y),
          fun x y => decide ((![0,1,0] : Fin 3 → ℕ) x = ![0,1,0] y),
          fun x y => decide ((![1,0,0] : Fin 3 → ℕ) x = ![1,0,0] y), fun _ _ => true] k) x y = true := by
    intro k x y
    fin_cases k
    · exact (decide_eq_true_iff (p := x = y)).symm
    · exact (decide_eq_true_iff (p := (![0,0,1] : Fin 3 → ℕ) x = ![0,0,1] y)).symm
    · exact (decide_eq_true_iff (p := (![0,1,0] : Fin 3 → ℕ) x = ![0,1,0] y)).symm
    · exact (decide_eq_true_iff (p := (![1,0,0] : Fin 3 → ℕ) x = ![1,0,0] y)).symm
    · exact iff_of_true trivial rfl
  rw [rep, rep] at e
  exact Bool.eq_iff_iff.mpr e

private lemma ker_ne {n : ℕ} {f g : Fin n → ℕ} (x y : Fin n) (h : ¬ (f x = f y ↔ g x = g y)) :
    Setoid.ker f ≠ Setoid.ker g := fun e => h (by
  have : Setoid.ker f x y ↔ Setoid.ker g x y := by rw [e]
  exact this)
private lemma bot_ne_ker {n : ℕ} {g : Fin n → ℕ} (x y : Fin n) (h : x ≠ y) (hg : g x = g y) :
    (⊥ : Setoid (Fin n)) ≠ Setoid.ker g := fun e => h (by
  have : (⊥ : Setoid (Fin n)) x y := by rw [e]; exact hg
  exact this)
private lemma ker_ne_top {n : ℕ} {g : Fin n → ℕ} (x y : Fin n) (hg : g x ≠ g y) :
    Setoid.ker g ≠ ⊤ := fun e => hg (by
  have : Setoid.ker g x y := by rw [e]; trivial
  exact this)
private lemma bot_ne_top' {n : ℕ} (x y : Fin n) (h : x ≠ y) : (⊥ : Setoid (Fin n)) ≠ ⊤ := fun e => h (by
  have : (⊥ : Setoid (Fin n)) x y := by rw [e]; trivial
  exact this)

private lemma n5_four : IsN5 (⊥ : Setoid (Fin 4)) q1 q2 q3 ⊤ := by
  have le12 : q1 ≤ q2 := by
    intro x y h
    have : ∀ x y : Fin 4, (![0,0,1,2] : Fin 4 → ℕ) x = ![0,0,1,2] y →
        (![0,0,1,1] : Fin 4 → ℕ) x = ![0,0,1,1] y := by decide
    exact this x y h
  have ne12 : q1 ≠ q2 := ker_ne 2 3 (by decide)
  have j1 : q1 ⊔ q3 = ⊤ := by
    refine sup_link _ _ (fun x => ?_)
    fin_cases x
    · exact (q1 ⊔ q3).refl' _
    · exact L (show q1 1 0 from rfl)
    · exact R (show q3 2 0 from rfl)
    · exact tr (R (show q3 3 1 from rfl)) (L (show q1 1 0 from rfl))
  have j2 : q2 ⊔ q3 = ⊤ := le_antisymm le_top (j1 ▸ sup_le_sup_right le12 _)
  refine ⟨?_, lt_of_le_of_ne le12 ne12, bot_ker _ _ (by decide), bot_ker _ _ (by decide), j1, j2⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨bot_ne_ker 0 1 (by decide) (by decide), bot_ne_ker 0 1 (by decide) (by decide),
      bot_ne_ker 0 2 (by decide) (by decide), bot_ne_top' 0 1 (by decide)⟩,
    ⟨ne12, ker_ne 0 1 (by decide), ker_ne_top 0 2 (by decide)⟩,
    ⟨ker_ne 0 1 (by decide), ker_ne_top 0 2 (by decide)⟩, ker_ne_top 0 1 (by decide)⟩

private lemma m3_four : IsM3 (⊥ : Setoid (Fin 4)) r1 r2 r3 r4 := by
  have sup_eq : ∀ s t : Setoid (Fin 4), s ≤ r4 → t ≤ r4 → (s ⊔ t) 1 0 → (s ⊔ t) 2 0 → s ⊔ t = r4 := by
    intro s t hs ht h1 h2
    refine le_antisymm (sup_le hs ht) (fun x y h => ?_)
    have all : ∀ z : Fin 4, z ≠ 3 → (s ⊔ t) z 0 := by
      intro z hz
      fin_cases z
      · exact (s ⊔ t).refl' _
      · exact h1
      · exact h2
      · exact absurd rfl hz
    have h' : ∀ x y : Fin 4, (![0,0,0,1] : Fin 4 → ℕ) x = ![0,0,0,1] y →
        x = y ∨ (x ≠ 3 ∧ y ≠ 3) := by decide
    rcases h' x y h with rfl | ⟨hx, hy⟩
    · exact (s ⊔ t).refl' _
    · exact tr (all x hx) ((s ⊔ t).symm' (all y hy))
  have le4 : ∀ f : Fin 4 → ℕ, (∀ x y, f x = f y → (![0,0,0,1] : Fin 4 → ℕ) x = ![0,0,0,1] y) →
      Setoid.ker f ≤ r4 := fun f h x y e => h x y e
  have l1 : r1 ≤ r4 := le4 _ (by decide)
  have l2 : r2 ≤ r4 := le4 _ (by decide)
  have l3 : r3 ≤ r4 := le4 _ (by decide)
  refine ⟨?_, bot_ker _ _ (by decide), bot_ker _ _ (by decide), bot_ker _ _ (by decide),
    sup_eq _ _ l1 l2 (L (show r1 1 0 from rfl)) (R (show r2 2 0 from rfl)),
    sup_eq _ _ l1 l3 (L (show r1 1 0 from rfl))
      (tr (R (show r3 2 1 from rfl)) (L (show r1 1 0 from rfl))),
    sup_eq _ _ l2 l3 (tr (R (show r3 1 2 from rfl)) (L (show r2 2 0 from rfl)))
      (L (show r2 2 0 from rfl))⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨bot_ne_ker 0 1 (by decide) (by decide), bot_ne_ker 0 2 (by decide) (by decide),
      bot_ne_ker 1 2 (by decide) (by decide), bot_ne_ker 0 1 (by decide) (by decide)⟩,
    ⟨ker_ne 0 1 (by decide), ker_ne 0 1 (by decide), ker_ne 0 2 (by decide)⟩,
    ⟨ker_ne 0 2 (by decide), ker_ne 0 1 (by decide)⟩, ker_ne 0 1 (by decide)⟩

/-- x.grp.order.modular-lattice.15.solution -/
theorem find_M3_or_N5 :
    -- (a)
    ({g : C33 | orderOf g = 3}.ncard = 8 ∧ {H : Subgroup C33 | Nat.card H = 3}.ncard = 4 ∧
      (∀ H K J : Subgroup C33, Nat.card H = 3 → Nat.card K = 3 → Nat.card J = 3 →
        H ≠ K → H ≠ J → K ≠ J → IsM3 ⊥ H K J ⊤)) ∧
    -- (b)
    IsM3 (⊥ : Subgroup S3) (zpowers (swap 0 1)) (zpowers (swap 0 2)) (zpowers (swap 1 2)) ⊤ ∧
    -- (c)
    (IsM3 (⊥ : Setoid (Fin 3)) (Setoid.ker ![0, 0, 1]) (Setoid.ker ![0, 1, 0])
        (Setoid.ker ![1, 0, 0]) ⊤ ∧
      ∀ s : Setoid (Fin 3), s = ⊥ ∨ s = Setoid.ker ![0, 0, 1] ∨ s = Setoid.ker ![0, 1, 0] ∨
        s = Setoid.ker ![1, 0, 0] ∨ s = ⊤) ∧
    -- (d)
    ((∀ (α : Type) (s t : Setoid α), (∀ x y, (s ⊓ t) x y ↔ s x y ∧ t x y) ∧
        s ⊔ t = Relation.EqvGen.setoid (fun x y => s x y ∨ t x y)) ∧
      IsN5 (⊥ : Setoid (Fin 4)) (Setoid.ker ![0, 0, 1, 2]) (Setoid.ker ![0, 0, 1, 1])
        (Setoid.ker ![0, 1, 0, 1]) ⊤ ∧
      ¬ IsModularLattice (Setoid (Fin 4)) ∧
      IsM3 (⊥ : Setoid (Fin 4)) (Setoid.ker ![0, 0, 1, 2]) (Setoid.ker ![0, 1, 0, 2])
        (Setoid.ker ![1, 0, 0, 2]) (Setoid.ker ![0, 0, 0, 1])) := by
  refine ⟨⟨?_, count3, ?_⟩, ?_, ⟨m3_three, five⟩, ?_, n5_four, ?_, m3_four⟩
  · have e : {g : C33 | orderOf g = 3} = {(1 : C33)}ᶜ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro h rfl; rw [orderOf_one] at h; omega
      · intro h; rw [← Nat.card_zpowers]; exact ord3 g h
    have := Set.ncard_add_ncard_compl ({(1 : C33)} : Set C33)
    rw [Set.ncard_singleton, card_C33] at this
    rw [e]; omega
  · intro H K J hH hK hJ a b c
    exact m3_of_prime (p := 3) (by decide) card_C33 ar9 (by omega) hH hK hJ a b c
  · exact m3_of_prime (p := 2) Nat.prime_two card_S3 ar6 (by omega) cT0 cT1 cT2 ne01 ne02 ne12
  · intro α s t
    exact ⟨fun x y => Iff.rfl, Setoid.sup_eq_eqvGen s t⟩
  · intro hm
    obtain ⟨_, lt, i1, i2, j1, j2⟩ := n5_four
    have := hm.sup_inf_le_assoc_of_le q3 lt.le
    rw [j1, top_inf_eq, inf_comm q3, i2, sup_bot_eq] at this
    exact absurd this (not_le_of_gt lt)

/-! ### Exercise 17: dihedral groups -/

private lemma modular_two_primes (G : Type u) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = p * q) : IsModularLattice (Subgroup G) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  refine ⟨fun {x} y {z} hxz => ?_⟩
  by_cases h0 : x = ⊥
  · simp [h0]
  by_cases h1 : x = z
  · subst h1; exact le_trans inf_le_right le_sup_left
  by_cases h2 : z = ⊤
  · simp [h2]
  exfalso
  have dz : Nat.card z ∣ p * q := hG ▸ Subgroup.card_subgroup_dvd_card z
  have dx : Nat.card x ∣ Nat.card z := Subgroup.card_dvd_of_le hxz
  have x1 : Nat.card x ≠ 1 := fun h => h0 (Subgroup.eq_bot_of_card_eq _ h)
  have xz : Nat.card x ≠ Nat.card z := fun h => h1 (eq_of_le_card hxz h.ge)
  have zt : Nat.card z ≠ p * q := fun h => h2 (Subgroup.eq_top_of_card_eq _ (h.trans hG.symm))
  obtain ⟨k, hk⟩ := dx
  have k1 : k ≠ 1 := fun h => xz (by rw [hk, h, mul_one])
  obtain ⟨m, hm⟩ := dz
  have m1 : m ≠ 1 := fun h => zt (by rw [hm, h, mul_one])
  have e : p * q = Nat.card x * k * m := by rw [hm, hk]
  -- three factors larger than 1 cannot make a product of two primes
  have key : ∀ a b c : ℕ, p * q = a * b * c → a ≠ 1 → b ≠ 1 → c ≠ 1 → False := by
    intro a b c e a1 b1 c1
    have hpd : p ∣ a * b * c := e ▸ dvd_mul_right p q
    have aux : ∀ a b c : ℕ, p * q = a * b * c → p ∣ a → b ≠ 1 → c ≠ 1 → False := by
      rintro a b c e ⟨t, rfl⟩ b1 c1
      have : q = t * b * c := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [e]; ring
      rcases (Nat.dvd_prime hq).mp (show b ∣ q from ⟨t * c, by rw [this]; ring⟩) with h | h
      · exact b1 h
      rcases (Nat.dvd_prime hq).mp (show c ∣ q from ⟨t * b, by rw [this]; ring⟩) with h' | h'
      · exact c1 h'
      rw [h, h'] at this
      have q1 := hq.one_lt
      rcases Nat.eq_zero_or_pos t with rfl | tp
      · simp at this; omega
      · have : q * q ≤ t * q * q := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ tp
        have : q < q * q := by nlinarith
        omega
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact aux a b c e h b1 c1
      · exact aux b a c (by rw [e]; ring) h a1 c1
    · exact aux c a b (by rw [e]; ring) h a1 b1
  exact key _ _ _ e x1 k1 m1

open DihedralGroup

private def Ld {n d : ℕ} (hd : d ∣ n) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with
    | .r i => ZMod.castHom hd (ZMod d) i = 0
    | .sr i => ZMod.castHom hd (ZMod d) i = 0}
  one_mem' := by
    change ZMod.castHom hd (ZMod d) 0 = 0
    exact map_zero _
  mul_mem' := by
    rintro (i | i) (j | j) hi hj <;>
      simp only [Set.mem_setOf_eq, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] at hi hj ⊢ <;>
      simp only [map_add, map_sub, hi, hj, add_zero, sub_zero]
  inv_mem' := by
    rintro (i | i) hi
    · simp only [Set.mem_setOf_eq, inv_r] at hi ⊢; rw [map_neg, hi, neg_zero]
    · simpa only [Set.mem_setOf_eq, inv_sr] using hi

private lemma srsq {n : ℕ} (i : ZMod n) : (sr i : DihedralGroup n) * sr i = 1 := by
  rw [sr_mul_sr, sub_self]; rfl

private lemma gen_top {n : ℕ} (X : Subgroup (DihedralGroup n)) (hr : r 1 ∈ X) (hs : sr 0 ∈ X) :
    X = ⊤ := by
  have hri : ∀ i : ZMod n, (r i : DihedralGroup n) ∈ X := by
    intro i
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have := zpow_mem hr k
    rwa [r_one_zpow] at this
  refine eq_top_iff.mpr (fun x _ => ?_)
  rcases x with i | i
  · exact hri i
  · have := mul_mem hs (hri i)
    rwa [sr_mul_r, zero_add] at this

private lemma r_ne_sr {n : ℕ} (i j : ZMod n) : (r i : DihedralGroup n) ≠ sr j := by
  intro h; cases h

private lemma r_eq_one {n : ℕ} {i : ZMod n} (h : (r i : DihedralGroup n) = 1) : i = 0 := by
  rw [DihedralGroup.one_def] at h; exact DihedralGroup.r.inj h

private lemma ss_top (n : ℕ) : zpowers (sr 0 : DihedralGroup n) ⊔ zpowers (sr 1) = ⊤ := by
  have h0 : (sr 0 : DihedralGroup n) ∈ zpowers (sr 0 : DihedralGroup n) ⊔ zpowers (sr 1) :=
    Subgroup.mem_sup_left (mem_zpowers _)
  have h1 : (sr 1 : DihedralGroup n) ∈ zpowers (sr 0 : DihedralGroup n) ⊔ zpowers (sr 1) :=
    Subgroup.mem_sup_right (mem_zpowers _)
  refine gen_top _ ?_ h0
  have := mul_mem h0 h1
  rwa [sr_mul_sr, sub_zero] at this

private lemma not_modular (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ¬ IsModularLattice (Subgroup (DihedralGroup n)) := by
  intro hm
  obtain ⟨d, hd, d2, dn⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
  haveI : Fact (1 < d) := ⟨d2⟩
  have hHL : zpowers (sr 0 : DihedralGroup n) ≤ Ld hd := by
    rw [zpowers_le]; change ZMod.castHom hd (ZMod d) 0 = 0; exact map_zero _
  have h1L : (sr 1 : DihedralGroup n) ∉ Ld hd := by
    change ¬ ZMod.castHom hd (ZMod d) 1 = 0
    rw [map_one]; exact one_ne_zero
  have KL : zpowers (sr 1 : DihedralGroup n) ⊓ Ld hd = ⊥ := by
    refine eq_bot_iff.mpr (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ := mem_inf.mp hx
    rcases (mem_zp2 (srsq 1)).mp hx1 with rfl | rfl
    · exact one_mem _
    · exact absurd hx2 h1L
  have := hm.sup_inf_le_assoc_of_le (zpowers (sr 1 : DihedralGroup n)) hHL
  rw [ss_top, top_inf_eq, KL, sup_bot_eq] at this
  have rd : (r (d : ZMod n) : DihedralGroup n) ∈ Ld hd := by
    change ZMod.castHom hd (ZMod d) (d : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_self]
  rcases (mem_zp2 (srsq 0)).mp (this rd) with h | h
  · have h' := r_eq_one h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  · exact r_ne_sr _ _ h

/-- x.grp.order.modular-lattice.17.solution -/
theorem dihedral_modular_iff :
    (∀ n : ℕ, 3 ≤ n → (IsModularLattice (Subgroup (DihedralGroup n)) ↔ n.Prime)) ∧
    (∀ n : ℕ, 3 ≤ n → ¬ IsCyclic (DihedralGroup n) ∧
      ¬ (∀ x y z : Subgroup (DihedralGroup n), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))) ∧
    (∀ n : ℕ, 3 ≤ n →
      zpowers (sr 0 : DihedralGroup n) ⊓ zpowers (r 1) = ⊥ ∧
      zpowers (sr 1 : DihedralGroup n) ⊓ zpowers (r 1) = ⊥ ∧
      zpowers (sr 0 : DihedralGroup n) ⊔ zpowers (r 1) = ⊤ ∧
      zpowers (sr 1 : DihedralGroup n) ⊔ zpowers (r 1) = ⊤) ∧
    (∀ (G : Type u) [Group G] (x y z : Subgroup G) [x.Normal] [y.Normal] [z.Normal], x ≤ z →
      x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    (∀ (G : Type u) [Group G] (p q : ℕ), p.Prime → q.Prime → Nat.card G = p * q →
      IsModularLattice (Subgroup G)) := by
  have meets : ∀ n : ℕ, 3 ≤ n →
      zpowers (sr 0 : DihedralGroup n) ⊓ zpowers (r 1) = ⊥ ∧
      zpowers (sr 1 : DihedralGroup n) ⊓ zpowers (r 1) = ⊥ := by
    intro n _
    have key : ∀ i : ZMod n, zpowers (sr i : DihedralGroup n) ⊓ zpowers (r 1) = ⊥ := by
      intro i
      refine eq_bot_iff.mpr (fun x hx => ?_)
      obtain ⟨hx1, hx2⟩ := mem_inf.mp hx
      rcases (mem_zp2 (srsq i)).mp hx1 with rfl | rfl
      · exact one_mem _
      · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx2
        rw [r_one_zpow] at hk
        exact absurd hk (r_ne_sr _ _)
    exact ⟨key 0, key 1⟩
  have joins : ∀ n : ℕ,
      zpowers (sr 0 : DihedralGroup n) ⊔ zpowers (r 1) = ⊤ ∧
      zpowers (sr 1 : DihedralGroup n) ⊔ zpowers (r 1) = ⊤ := by
    intro n
    refine ⟨gen_top _ (Subgroup.mem_sup_right (mem_zpowers _)) (Subgroup.mem_sup_left (mem_zpowers _)),
      gen_top _ (Subgroup.mem_sup_right (mem_zpowers _)) ?_⟩
    have h1 : (sr 1 : DihedralGroup n) ∈ zpowers (sr 1 : DihedralGroup n) ⊔ zpowers (r 1) :=
      Subgroup.mem_sup_left (mem_zpowers _)
    have h2 : (r 1 : DihedralGroup n) ∈ zpowers (sr 1 : DihedralGroup n) ⊔ zpowers (r 1) :=
      Subgroup.mem_sup_right (mem_zpowers _)
    have h := mul_mem h1 (inv_mem h2)
    have h' : (sr 1 : DihedralGroup n) * (r 1)⁻¹ = sr 0 := by
      rw [inv_r, sr_mul_r, add_neg_cancel]
    exact h' ▸ h
  refine ⟨?_, ?_, fun n hn => ⟨(meets n hn).1, (meets n hn).2, (joins n).1, (joins n).2⟩, ?_,
    fun G _ p q hp hq h => modular_two_primes G p q hp hq h⟩
  · intro n hn
    constructor
    · intro hm
      by_contra h
      exact not_modular n (by omega) h hm
    · intro hp
      exact modular_two_primes _ 2 n Nat.prime_two hp (by rw [DihedralGroup.nat_card])
  · intro n hn
    haveI : Fact (1 < n) := ⟨by omega⟩
    constructor
    · intro hc
      letI := IsCyclic.commGroup (α := DihedralGroup n)
      have hcomm : (r 1 : DihedralGroup n) * sr 0 = sr 0 * r 1 := mul_comm _ _
      rw [r_mul_sr, sr_mul_r, zero_sub, zero_add] at hcomm
      have h2 : (-1 : ZMod n) = 1 := DihedralGroup.sr.inj hcomm
      have h3 : ((2 : ℕ) : ZMod n) = 0 := by
        have : (2 : ZMod n) = 0 := by linear_combination -h2
        exact_mod_cast this
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
    · intro h
      have := h (zpowers (r 1)) (zpowers (sr 0)) (zpowers (sr 1))
      rw [ss_top, inf_top_eq, inf_comm, (meets n hn).1, inf_comm, (meets n hn).2, sup_bot_eq] at this
      have h1 : (r 1 : DihedralGroup n) = 1 := mem_bot.mp (this ▸ mem_zpowers _)
      exact one_ne_zero (r_eq_one h1)
  · intro G _ x y z _ _ _ h
    refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)) ?_
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_inf.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hw1
    have hbz : b ∈ z := by
      have := mul_mem (inv_mem (h ha)) hw2
      rwa [inv_mul_cancel_left] at this
    exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right (mem_inf.mpr ⟨hb, hbz⟩))

/-! ### Exercise 18: complements -/

private lemma complemented_of_atoms (L : Type u) [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [Finite L] (h : IsLUB {a : L | IsAtom a} ⊤) (x : L) : ∃ y, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤ := by
  classical
  let S : Set L := {y | (∃ A : Finset L, (∀ a ∈ A, IsAtom a) ∧ y = A.sup id) ∧ x ⊓ y = ⊥}
  have hS : S.Nonempty := ⟨⊥, ⟨∅, by simp, by simp⟩, inf_bot_eq _⟩
  obtain ⟨y, hy⟩ := (Set.toFinite S).exists_maximal hS
  obtain ⟨⟨A, hA, hyA⟩, hxy⟩ := hy.prop
  refine ⟨y, hxy, ?_⟩
  by_contra hne
  have : ∃ p : L, IsAtom p ∧ ¬ p ≤ x ⊔ y := by
    by_contra hc
    push Not at hc
    exact hne (top_le_iff.mp (h.2 (fun p hp => hc p hp)))
  obtain ⟨p, hp, hpn⟩ := this
  have hp0 : p ⊓ (x ⊔ y) = ⊥ := by
    rcases hp.le_iff.mp (inf_le_left : p ⊓ (x ⊔ y) ≤ p) with e | e
    · exact e
    · exact absurd (e ▸ inf_le_right) hpn
  have hmod : (y ⊔ p) ⊓ (x ⊔ y) = y := by
    rw [sup_inf_assoc_of_le p (le_sup_right : y ≤ x ⊔ y), hp0, sup_bot_eq]
  have h1 : x ⊓ (y ⊔ p) ≤ y := by
    exact le_trans (le_inf inf_le_right (le_trans inf_le_left le_sup_left)) hmod.le
  have h2 : x ⊓ (y ⊔ p) = ⊥ := le_bot_iff.mp (hxy ▸ le_inf inf_le_left h1)
  have mem : y ⊔ p ∈ S := by
    refine ⟨⟨insert p A, ?_, ?_⟩, h2⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hp
      · exact hA a ha
    · rw [Finset.sup_insert, id, ← hyA, sup_comm]
  have := hy.le_of_ge mem le_sup_left
  exact hpn (le_trans (le_trans le_sup_right this) le_sup_right)

/-- x.grp.order.modular-lattice.18.solution -/
theorem complements_from_atoms :
    (∀ (L : Type u) [Lattice L] [BoundedOrder L] [IsModularLattice L] [Finite L],
      IsLUB {a : L | IsAtom a} ⊤ → ∀ x : L, ∃ y, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤) ∧
    (∀ (p : ℕ), p.Prime → ∀ (E : Type u) [CommGroup E] [Finite E], (∀ x : E, x ^ p = 1) →
      (∀ K : Subgroup E, IsAtom K ↔ Nat.card K = p) ∧
      ∀ H : Subgroup E, ∃ K : Subgroup E, H ⊓ K = ⊥ ∧ ∀ e : E, ∃ h ∈ H, ∃ k ∈ K, h * k = e) ∧
    (IsModularLattice (Fin 3) ∧ (∀ a : Fin 3, IsAtom a ↔ a = 1) ∧ (1 : Fin 3) ≠ ⊤ ∧
      ¬ ∃ b : Fin 3, (1 : Fin 3) ⊓ b = ⊥ ∧ (1 : Fin 3) ⊔ b = ⊤) := by
  refine ⟨fun L _ _ _ _ h x => complemented_of_atoms L h x, ?_, inferInstance, ?_, by decide, by decide⟩
  · intro p hp E _ _ hE
    haveI : Fact p.Prime := ⟨hp⟩
    have cz : ∀ x : E, x ≠ 1 → Nat.card (zpowers x) = p := fun x hx => by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (hE x) hx
    have atom_of : ∀ K : Subgroup E, Nat.card K = p → IsAtom K := by
      intro K hK
      refine ⟨fun h => ?_, fun J hJ => ?_⟩
      · rw [h, Subgroup.card_bot] at hK; exact hp.one_lt.ne hK
      · have hd : Nat.card J ∣ p := hK ▸ Subgroup.card_dvd_of_le hJ.le
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · exact Subgroup.eq_bot_of_card_eq _ h
        · exact absurd (eq_of_le_card hJ.le (by rw [h, hK])) hJ.ne
    have atoms : ∀ K : Subgroup E, IsAtom K ↔ Nat.card K = p := by
      intro K
      refine ⟨fun hK => ?_, atom_of K⟩
      obtain ⟨⟨g, hg⟩, h⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK.1
      have hg1 : g ≠ 1 := fun e => h (Subtype.ext e)
      rcases hK.le_iff.mp (zpowers_le.mpr hg) with h | h
      · exact absurd (zpowers_eq_bot.mp h) hg1
      · rw [← h]; exact cz g hg1
    refine ⟨atoms, fun H => ?_⟩
    have lub : IsLUB {K : Subgroup E | IsAtom K} ⊤ := by
      refine ⟨fun _ _ => le_top, fun U hU x _ => ?_⟩
      by_cases hx : x = 1
      · subst hx; exact one_mem _
      · exact hU (atom_of _ (cz x hx)) (mem_zpowers x)
    obtain ⟨K, h1, h2⟩ := complemented_of_atoms (Subgroup E) lub H
    refine ⟨K, h1, fun e => ?_⟩
    have : e ∈ H ⊔ K := h2 ▸ mem_top e
    exact mem_sup.mp this
  · intro a
    constructor
    · intro ha
      have h0 : a ≠ ⊥ := ha.1
      have h2 : a ≠ 2 := by
        rintro rfl
        exact absurd (ha.2 1 (by decide)) (by decide)
      have : ∀ b : Fin 3, b ≠ 0 → b ≠ 2 → b = 1 := by decide
      exact this a h0 h2
    · rintro rfl
      refine ⟨by decide, fun b hb => ?_⟩
      revert hb; revert b; decide

/-! ### Order isomorphisms, exercise 1 -/

def Pres {P : Type u} (le : P → P → Prop) (f : P → P) : Prop := ∀ x y, le x y → le (f x) (f y)
def Rev {P : Type u} (le : P → P → Prop) (f : P → P) : Prop := ∀ x y, le x y → le (f y) (f x)
def Emb {P : Type u} (le : P → P → Prop) (f : P → P) : Prop := ∀ x y, le x y ↔ le (f x) (f y)
def Iso {P : Type u} (le : P → P → Prop) (f : P → P) : Prop :=
  Function.Bijective f ∧ Emb le f

abbrev D12 := {d : ℕ // d ∈ Nat.divisors 12}

private def dual12 (d : D12) : D12 :=
  ⟨12 / d.1, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2), by decide⟩⟩

/-- x.grp.order.order-isomorphism.01.solution -/
theorem classify_seven_maps :
    -- (a)
    (Pres (· ≤ ·) (fun n : ℕ => n + 1) ∧ Emb (· ≤ ·) (fun n : ℕ => n + 1) ∧
      ¬ Iso (· ≤ ·) (fun n : ℕ => n + 1) ∧ ¬ Rev (· ≤ ·) (fun n : ℕ => n + 1)) ∧
    -- (b)
    (¬ Pres (· ∣ ·) (fun n : ℕ => n + 1) ∧ ¬ Rev (· ∣ ·) (fun n : ℕ => n + 1) ∧
      ¬ Emb (· ∣ ·) (fun n : ℕ => n + 1) ∧ ¬ Iso (· ∣ ·) (fun n : ℕ => n + 1)) ∧
    -- (c)
    (Pres (· ≤ ·) (fun n : ℕ => 2 * n) ∧ Emb (· ≤ ·) (fun n : ℕ => 2 * n) ∧
      ¬ Iso (· ≤ ·) (fun n : ℕ => 2 * n) ∧ ¬ Rev (· ≤ ·) (fun n : ℕ => 2 * n)) ∧
    -- (d)
    (Pres (· ∣ ·) (fun n : ℕ => 2 * n) ∧ Emb (· ∣ ·) (fun n : ℕ => 2 * n) ∧
      ¬ Iso (· ∣ ·) (fun n : ℕ => 2 * n) ∧ ¬ Rev (· ∣ ·) (fun n : ℕ => 2 * n)) ∧
    -- (e)
    (∃ f : D12 → D12, (∀ d, (f d).1 = 12 / d.1) ∧ Function.Bijective f ∧
      (∀ x y : D12, x.1 ∣ y.1 ↔ (f y).1 ∣ (f x).1) ∧ Rev (fun x y : D12 => x.1 ∣ y.1) f ∧
      ¬ Pres (fun x y : D12 => x.1 ∣ y.1) f ∧ ¬ Emb (fun x y : D12 => x.1 ∣ y.1) f ∧
      ¬ Iso (fun x y : D12 => x.1 ∣ y.1) f) ∧
    -- (f)
    (Function.Bijective (fun A : Set (Fin 3) => Aᶜ) ∧
      (∀ A B : Set (Fin 3), A ⊆ B ↔ Bᶜ ⊆ Aᶜ) ∧ Rev (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ) ∧
      ¬ Pres (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ) ∧ ¬ Emb (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ) ∧
      ¬ Iso (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ)) ∧
    -- (g)
    (Pres (· ∣ ·) (fun n : ℕ => n ^ 2) ∧ Emb (· ∣ ·) (fun n : ℕ => n ^ 2) ∧
      ¬ Iso (· ∣ ·) (fun n : ℕ => n ^ 2) ∧ ¬ Rev (· ∣ ·) (fun n : ℕ => n ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : Emb (· ≤ ·) (fun n : ℕ => n + 1) := fun x y => by simp
    refine ⟨fun x y h => (e x y).mp h, e, fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := h.1.2 0
      exact Nat.succ_ne_zero n hn
    · have := h 0 1 (Nat.zero_le _)
      simp at this
  · have np : ¬ Pres (· ∣ ·) (fun n : ℕ => n + 1) := fun h =>
      absurd (h 1 2 (by decide)) (by decide)
    have nr : ¬ Rev (· ∣ ·) (fun n : ℕ => n + 1) := fun h =>
      absurd (h 1 2 (by decide)) (by decide)
    have ne : ¬ Emb (· ∣ ·) (fun n : ℕ => n + 1) := fun h => np (fun x y => (h x y).mp)
    exact ⟨np, nr, ne, fun h => ne h.2⟩
  · have e : Emb (· ≤ ·) (fun n : ℕ => 2 * n) := fun x y => by simp
    refine ⟨fun x y h => (e x y).mp h, e, fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := h.1.2 1
      simp only at hn; omega
    · have := h 0 1 (Nat.zero_le _)
      simp at this
  · have e : Emb (· ∣ ·) (fun n : ℕ => 2 * n) := fun x y =>
      (Nat.mul_dvd_mul_iff_left (by omega)).symm
    refine ⟨fun x y h => (e x y).mp h, e, fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := h.1.2 1
      simp only at hn; omega
    · exact absurd (h 1 2 (by decide)) (by decide)
  · have key : ∀ x y : D12, x.1 ∣ y.1 ↔ (dual12 y).1 ∣ (dual12 x).1 := by
      unfold dual12; decide
    have np : ¬ Pres (fun x y : D12 => x.1 ∣ y.1) dual12 := fun h =>
      absurd (h ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) (by unfold dual12; decide)
    have ne : ¬ Emb (fun x y : D12 => x.1 ∣ y.1) dual12 := fun h => np (fun x y => (h x y).mp)
    have inv : Function.Involutive dual12 := by
      unfold Function.Involutive dual12; decide
    exact ⟨dual12, fun _ => rfl, inv.bijective, key, fun x y => (key x y).mp, np, ne,
      fun h => ne h.2⟩
  · have key : ∀ A B : Set (Fin 3), A ⊆ B ↔ Bᶜ ⊆ Aᶜ := fun A B => Set.compl_subset_compl.symm
    have np : ¬ Pres (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ) := fun h => by
      have := h ∅ Set.univ (Set.empty_subset _)
      simp only [Set.compl_empty, Set.compl_univ] at this
      exact this (Set.mem_univ (0 : Fin 3))
    have ne : ¬ Emb (· ⊆ ·) (fun A : Set (Fin 3) => Aᶜ) := fun h => np (fun x y => (h x y).mp)
    exact ⟨compl_involutive.bijective, key, fun x y => (key x y).mp, np, ne, fun h => ne h.2⟩
  · have e : Emb (· ∣ ·) (fun n : ℕ => n ^ 2) := fun x y => (Nat.pow_dvd_pow_iff two_ne_zero).symm
    refine ⟨fun x y h => (e x y).mp h, e, fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := h.1.2 2
      simp only at hn
      have : n < 2 := by nlinarith
      interval_cases n <;> omega
    · exact absurd (h 1 2 (by decide)) (by decide)

/-! ### Exercise 2: rules on subgroups -/

private def A3 : Subgroup S3 := alternatingGroup (Fin 3)
private def c3 : S3 := swap 0 1 * swap 1 2

private lemma inv2 (a b : Fin 3) : (swap a b : S3) * swap a b = 1 := swap_mul_self _ _

private lemma c3_A : c3 ∈ A3 := by
  unfold A3 c3; rw [Equiv.Perm.mem_alternatingGroup]; decide
private lemma t_notA (a b : Fin 3) (h : a ≠ b) : (swap a b : S3) ∉ A3 := by
  unfold A3; rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap h]; decide
private lemma A3_ne_bot : A3 ≠ ⊥ := fun h => by
  have := c3_A
  rw [h, mem_bot] at this
  exact absurd this (by unfold c3; decide)
private lemma A3_ne_top : A3 ≠ ⊤ := fun h => t_notA 0 1 (by decide) (h ▸ mem_top _)

private lemma T_ne_bot (a b : Fin 3) (h : a ≠ b) : zpowers (swap a b : S3) ≠ ⊥ := fun e => by
  have := card_swap a b h
  rw [e, Subgroup.card_bot] at this
  omega
private lemma T_ne_top (a b : Fin 3) (h : a ≠ b) : zpowers (swap a b : S3) ≠ ⊤ := fun e => by
  have := card_swap a b h
  rw [e, Subgroup.card_top, card_S3] at this
  omega

private lemma T_inf_A (a b : Fin 3) (h : a ≠ b) : zpowers (swap a b : S3) ⊓ A3 = ⊥ := by
  refine eq_bot_iff.mpr (fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_inf.mp hx
  rcases (mem_zp2 (inv2 a b)).mp h1 with rfl | rfl
  · exact one_mem _
  · exact absurd h2 (t_notA a b h)

private lemma T_sup_A (a b : Fin 3) (h : a ≠ b) : zpowers (swap a b : S3) ⊔ A3 = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [card_S3]
  have h2 : 2 ∣ Nat.card (zpowers (swap a b : S3) ⊔ A3 : Subgroup S3) := by
    have := Subgroup.card_dvd_of_le (le_sup_left : zpowers (swap a b : S3) ≤ zpowers (swap a b) ⊔ A3)
    rwa [card_swap a b h] at this
  have c3o : Nat.card (zpowers c3) = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by unfold c3; decide) (by unfold c3; decide)
  have h3 : 3 ∣ Nat.card (zpowers (swap a b : S3) ⊔ A3 : Subgroup S3) := by
    have := Subgroup.card_dvd_of_le (show zpowers c3 ≤ zpowers (swap a b : S3) ⊔ A3 from
      le_trans (zpowers_le.mpr c3_A) le_sup_right)
    rwa [c3o] at this
  have hd := Subgroup.card_subgroup_dvd_card (zpowers (swap a b : S3) ⊔ A3)
  rw [card_S3] at hd
  exact Nat.dvd_antisymm hd (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3)

private lemma transp : ∀ g : S3, g * g = 1 → g ≠ 1 → g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2 := by
  decide
private lemma cyc : ∀ g : S3, g * g * g = 1 → g ≠ 1 → g = c3 ∨ g = c3 * c3 := by
  unfold c3; decide

private lemma card_c3 : Nat.card (zpowers c3) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by unfold c3; decide) (by unfold c3; decide)

private lemma A3_eq : A3 = zpowers c3 := by
  refine (eq_of_le_card (zpowers_le.mpr c3_A) ?_).symm
  rw [card_c3]
  have hd := Subgroup.card_subgroup_dvd_card A3
  rw [card_S3] at hd
  have : Nat.card A3 ≠ 6 := fun h => A3_ne_top (Subgroup.eq_top_of_card_eq _ (by rw [h, card_S3]))
  have h3 : 3 ∣ Nat.card A3 := by
    have := Subgroup.card_dvd_of_le (zpowers_le.mpr c3_A)
    rwa [card_c3] at this
  have : ∀ d ∈ Nat.divisors 6, 3 ∣ d → d ≠ 6 → d ≤ 3 := by decide
  exact this _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h3 ‹_›

private lemma subS3 (H : Subgroup S3) : H = ⊥ ∨ H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨
    H = zpowers (swap 1 2) ∨ H = A3 ∨ H = ⊤ := by
  have hd := Subgroup.card_subgroup_dvd_card H
  rw [card_S3] at hd
  have cases : ∀ d ∈ Nat.divisors 6, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by decide
  have gen : ∀ p : ℕ, p.Prime → Nat.card H = p →
      ∃ g : S3, g ∈ H ∧ g ≠ 1 ∧ g ^ p = 1 ∧ H = zpowers g := by
    intro p hp hc
    have hb : H ≠ ⊥ := fun h => by
      rw [h, Subgroup.card_bot] at hc; exact hp.one_lt.ne hc
    obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
    have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
    have hpow : g ^ p = 1 := by
      have := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
      rw [hc] at this
      exact congrArg Subtype.val this
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨g, hg, hg1', hpow, (eq_of_le_card (zpowers_le.mpr hg) ?_).symm⟩
    rw [Nat.card_zpowers, orderOf_eq_prime hpow hg1', hc]
  rcases cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
  · exact Or.inl (Subgroup.eq_bot_of_card_eq _ h)
  · obtain ⟨g, _, g1, gp, e⟩ := gen 2 Nat.prime_two h
    rw [pow_two] at gp
    rcases transp g gp g1 with rfl | rfl | rfl
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · obtain ⟨g, gm, g1, gp, e⟩ := gen 3 (by decide) h
    rw [pow_succ, pow_two] at gp
    right; right; right; right; left
    rw [e, A3_eq]
    rcases cyc g gp g1 with rfl | rfl
    · rfl
    · refine eq_of_le_card (zpowers_le.mpr (mul_mem (mem_zpowers _) (mem_zpowers _))) ?_
      rw [← e, h, card_c3]
  · right; right; right; right; right
    exact Subgroup.eq_top_of_card_eq _ (by rw [h, card_S3])

private lemma cent_zp (g x : S3) : x ∈ centralizer (zpowers g : Set S3) ↔ g * x = x * g := by
  rw [zpowers_eq_closure, centralizer_closure, mem_centralizer_iff]
  simp

private lemma cent_bot (G : Type u) [Group G] : centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_centralizer_iff]
  intro h hh
  rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hh
  rw [hh, one_mul, mul_one]

private lemma cent_T (a b : Fin 3) (h : a ≠ b) :
    centralizer (zpowers (swap a b : S3) : Set S3) = zpowers (swap a b) := by
  have key : ∀ a b : Fin 3, a ≠ b → ∀ x : S3, (swap a b * x = x * swap a b ↔ x = 1 ∨ x = swap a b) := by
    decide
  ext x
  rw [cent_zp, mem_zp2 (inv2 a b), key a b h]

private lemma cent_A : centralizer (A3 : Set S3) = A3 := by
  have key : ∀ x : S3, c3 * x = x * c3 → x = 1 ∨ x = c3 ∨ x = c3 * c3 := by unfold c3; decide
  ext x
  rw [A3_eq, cent_zp]
  constructor
  · intro h
    rcases key x h with rfl | h' | h'
    · exact one_mem _
    · exact h' ▸ mem_zpowers _
    · exact h' ▸ mul_mem (mem_zpowers _) (mem_zpowers _)
  · intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
    exact ((Commute.refl c3).zpow_right k).eq

private lemma cent_top : centralizer ((⊤ : Subgroup S3) : Set S3) = ⊥ := by
  have key : ∀ x : S3, swap 0 1 * x = x * swap 0 1 → swap 0 2 * x = x * swap 0 2 → x = 1 := by
    decide
  refine eq_bot_iff.mpr (fun x hx => ?_)
  rw [mem_centralizer_iff] at hx
  exact mem_bot.mpr (key x (hx _ (mem_top _)) (hx _ (mem_top _)))

private lemma cent_inv (H : Subgroup S3) :
    centralizer (centralizer (H : Set S3) : Set S3) = H := by
  rcases subS3 H with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cent_bot, cent_top]
  · rw [cent_T 0 1 (by decide), cent_T 0 1 (by decide)]
  · rw [cent_T 0 2 (by decide), cent_T 0 2 (by decide)]
  · rw [cent_T 1 2 (by decide), cent_T 1 2 (by decide)]
  · rw [cent_A, cent_A]
  · rw [cent_top, cent_bot]

private lemma norm_T : normalizer (zpowers (swap 0 1 : S3) : Set S3) = zpowers (swap 0 1) := by
  have key : ∀ x : S3, (x * swap 0 1 * x⁻¹ = 1 ∨ x * swap 0 1 * x⁻¹ = swap 0 1) →
      x = 1 ∨ x = swap 0 1 := by decide
  refine le_antisymm (fun x hx => ?_) le_normalizer
  have := (mem_normalizer_iff.mp hx (swap 0 1)).mp (mem_zpowers _)
  rw [mem_zp2 (inv2 0 1)] at this ⊢
  exact key x this

private lemma core_T (a b : Fin 3) (h : a ≠ b) : (zpowers (swap a b : S3)).normalCore = ⊥ := by
  have key : ∀ a b : Fin 3, a ≠ b → ∀ x : S3,
      (∀ g : S3, g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = swap a b) → x = 1 := by decide
  refine eq_bot_iff.mpr (fun x hx => mem_bot.mpr (key a b h x (fun g => ?_)))
  exact (mem_zp2 (inv2 a b)).mp (hx g)

private lemma ncl_T (a b : Fin 3) (h : a ≠ b) :
    normalClosure (zpowers (swap a b : S3) : Set S3) = ⊤ := by
  have key : ∀ a b : Fin 3, a ≠ b → ∃ g : S3, g * swap a b * g⁻¹ ≠ swap a b ∧
      g * swap a b * g⁻¹ ≠ 1 := by decide
  obtain ⟨g, g1, g2⟩ := key a b h
  set N := normalClosure (zpowers (swap a b : S3) : Set S3) with hN
  have m1 : swap a b ∈ N := subset_normalClosure (mem_zpowers _)
  have m2 : g * swap a b * g⁻¹ ∈ N := (normalClosure_normal).conj_mem _ m1 g
  have c2 : Nat.card (zpowers (g * swap a b * g⁻¹)) = 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ g2
    rw [pow_two, show g * swap a b * g⁻¹ * (g * swap a b * g⁻¹) = g * (swap a b * swap a b) * g⁻¹ by
      group, inv2, mul_one, mul_inv_cancel]
  have ne : zpowers (swap a b : S3) ≠ zpowers (g * swap a b * g⁻¹) :=
    zp_ne _ _ (by rw [mem_zp2 (inv2 a b)]; tauto)
  have top := sup_prime card_S3 ar6 (card_swap a b h) c2 ne
  exact top_le_iff.mp (top ▸ sup_le (zpowers_le.mpr m1) (zpowers_le.mpr m2))

/-- x.grp.order.order-isomorphism.02.solution -/
theorem subgroup_rules :
    -- (a)
    (∀ (G : Type u) [Group G] (g : G), ∃ e : Subgroup G ≃o Subgroup G,
      ∀ H : Subgroup G, e H = H.map (MulAut.conj g).toMonoidHom) ∧
    -- (b)
    (∀ (G : Type u) [Group G] (K : Subgroup G), Monotone (fun H : Subgroup G => H ⊓ K)) ∧
    -- (c)
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      (∀ H : Subgroup G, ((H ⊔ N : Subgroup G) : Set G) =
          {x | ∃ h ∈ H, ∃ n ∈ N, h * n = x}) ∧ Monotone (fun H : Subgroup G => H ⊔ N)) ∧
    -- (d)
    (∀ (G : Type u) [Group G], Antitone (fun H : Subgroup G => centralizer (H : Set G))) ∧
    -- (f)
    (∀ (G : Type u) [Group G], Monotone (fun H : Subgroup G => H.normalCore) ∧
      ∀ H : Subgroup G, (H.normalCore : Set G) = {x | ∀ g : G, g * x * g⁻¹ ∈ H}) ∧
    -- (g)
    (∀ (G : Type u) [Group G], Monotone (fun H : Subgroup G => normalClosure (H : Set G))) ∧
    -- S₃, (a): an embedding, not order-reversing
    (∀ g : Perm (Fin 3),
      let f := fun H : Subgroup (Perm (Fin 3)) => H.map (MulAut.conj g).toMonoidHom;
      (∀ H K, H ≤ K ↔ f H ≤ f K) ∧ ¬ Antitone f) ∧
    -- (b)
    (let f := fun H : Subgroup (Perm (Fin 3)) => H ⊓ alternatingGroup (Fin 3);
      ¬ Antitone f ∧ ¬ (∀ H K, H ≤ K ↔ f H ≤ f K)) ∧
    -- (c)
    (let f := fun H : Subgroup (Perm (Fin 3)) => H ⊔ alternatingGroup (Fin 3);
      ¬ Antitone f ∧ ¬ (∀ H K, H ≤ K ↔ f H ≤ f K)) ∧
    -- (d)
    (let f := fun H : Subgroup (Perm (Fin 3)) => centralizer (H : Set (Perm (Fin 3)));
      Function.Bijective f ∧ (∀ H K, H ≤ K ↔ f K ≤ f H) ∧ ¬ Monotone f ∧
        ¬ (∀ H K, H ≤ K ↔ f H ≤ f K)) ∧
    -- (e)
    (let f := fun H : Subgroup (Perm (Fin 3)) => normalizer (H : Set (Perm (Fin 3)));
      ¬ Monotone f ∧ ¬ Antitone f ∧ ¬ (∀ H K, H ≤ K ↔ f H ≤ f K) ∧
        f ⊥ = ⊤ ∧ f (alternatingGroup (Fin 3)) = ⊤ ∧ f ⊤ = ⊤) ∧
    -- (f)
    (let f := fun H : Subgroup (Perm (Fin 3)) => H.normalCore;
      ¬ Antitone f ∧ ¬ (∀ H K, H ≤ K ↔ f H ≤ f K)) ∧
    -- (g)
    (let f := fun H : Subgroup (Perm (Fin 3)) => normalClosure (H : Set (Perm (Fin 3)));
      ¬ Antitone f ∧ ¬ (∀ H K, H ≤ K ↔ f H ≤ f K)) ∧
    -- the values on S₃ for (b), (c), (d), (f), (g)
    (∀ a b : Fin 3, a ≠ b →
      let T := zpowers (swap a b : Perm (Fin 3));
      T ⊓ alternatingGroup (Fin 3) = ⊥ ∧ T ⊔ alternatingGroup (Fin 3) = ⊤ ∧
        centralizer (T : Set (Perm (Fin 3))) = T ∧ T.normalCore = ⊥ ∧
        normalClosure (T : Set (Perm (Fin 3))) = ⊤) ∧
    centralizer ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊤ ∧
    centralizer (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) = alternatingGroup (Fin 3) ∧
    centralizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊥ ∧
    (⊥ : Subgroup (Perm (Fin 3))).normalCore = ⊥ := by
  have bt : ¬ (⊤ : Subgroup S3) ≤ ⊥ := fun h => T_ne_bot 0 1 (by decide) (le_bot_iff.mp (le_trans le_top h))
  have nemb : ∀ f : Subgroup S3 → Subgroup S3, f (zpowers (swap 0 1)) = f (zpowers (swap 0 2)) →
      ¬ (∀ H K, H ≤ K ↔ f H ≤ f K) := by
    intro f e h
    have : zpowers (swap 0 1 : S3) ≤ zpowers (swap 0 2) := (h _ _).mpr e.le
    exact ne01 (eq_of_le_card this (show Nat.card T1 ≤ Nat.card T0 by rw [cT1, cT0]))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a b h => ⟨T_inf_A a b h, T_sup_A a b h, cent_T a b h, core_T a b h, ncl_T a b h⟩,
    cent_bot _, cent_A, cent_top, le_bot_iff.mp (normalCore_le _)⟩
  · intro G _ g
    exact ⟨(MulAut.conj g).mapSubgroup, fun H => rfl⟩
  · intro G _ K H H' h
    exact inf_le_inf_right K h
  · intro G _ N _
    refine ⟨fun H => ?_, fun H H' h => sup_le_sup_right h N⟩
    ext x
    exact mem_sup_of_normal_right
  · intro G _ H H' h
    exact centralizer_le h
  · intro G _
    refine ⟨fun H H' h => normalCore_mono h, fun H => rfl⟩
  · intro G _ H H' h
    exact normalClosure_mono h
  · intro g f
    have e : ∀ H K, H ≤ K ↔ f H ≤ f K := fun H K =>
      ((MulAut.conj g).mapSubgroup.le_iff_le (x := H) (y := K)).symm
    refine ⟨e, fun h => ?_⟩
    have h1 : f ⊤ ≤ f ⊥ := h bot_le
    exact bt ((e _ _).mpr h1)
  · intro f
    refine ⟨fun h => ?_, nemb f ?_⟩
    · have h1 : f ⊤ ≤ f ⊥ := h bot_le
      simp only [f, top_inf_eq, bot_inf_eq] at h1
      exact A3_ne_bot (le_bot_iff.mp h1)
    · exact (T_inf_A 0 1 (by decide)).trans (T_inf_A 0 2 (by decide)).symm
  · intro f
    refine ⟨fun h => ?_, nemb f ?_⟩
    · have h1 : f ⊤ ≤ f ⊥ := h bot_le
      simp only [f, top_sup_eq, bot_sup_eq] at h1
      exact A3_ne_top (top_le_iff.mp h1)
    · exact (T_sup_A 0 1 (by decide)).trans (T_sup_A 0 2 (by decide)).symm
  · intro f
    have inv : Function.Involutive f := cent_inv
    have anti : ∀ H K, H ≤ K ↔ f K ≤ f H := by
      intro H K
      refine ⟨fun h => centralizer_le h, fun h => ?_⟩
      have h1 : f (f H) ≤ f (f K) := centralizer_le h
      rwa [inv, inv] at h1
    have nm : ¬ Monotone f := fun h => by
      have h1 : f ⊥ ≤ f ⊤ := h bot_le
      simp only [f, cent_bot, cent_top] at h1
      exact bt h1
    exact ⟨inv.bijective, anti, nm, fun h => nm (fun a b => (h a b).mp)⟩
  · intro f
    have fb : f ⊥ = ⊤ := normalizer_eq_top (⊥ : Subgroup S3)
    have ft : f ⊤ = ⊤ := normalizer_eq_top (⊤ : Subgroup S3)
    haveI : (alternatingGroup (Fin 3)).Normal := inferInstance
    have fa : f (alternatingGroup (Fin 3)) = ⊤ := normalizer_eq_top (alternatingGroup (Fin 3))
    have fT : f (zpowers (swap 0 1)) = zpowers (swap 0 1) := norm_T
    have nm : ¬ Monotone f := fun h => by
      have h1 : f ⊥ ≤ f (zpowers (swap 0 1)) := h bot_le
      rw [fb, fT] at h1
      exact T_ne_top 0 1 (by decide) (top_le_iff.mp h1)
    have na : ¬ Antitone f := fun h => by
      have h1 : f ⊤ ≤ f (zpowers (swap 0 1)) := h le_top
      rw [ft, fT] at h1
      exact T_ne_top 0 1 (by decide) (top_le_iff.mp h1)
    exact ⟨nm, na, fun h => nm (fun a b => (h a b).mp), fb, fa, ft⟩
  · intro f
    refine ⟨fun h => ?_, nemb f ?_⟩
    · have h1 : f ⊤ ≤ f ⊥ := h bot_le
      have a : f ⊤ = ⊤ := top_le_iff.mp (normal_le_normalCore.mpr le_rfl)
      have b : f ⊥ = ⊥ := le_bot_iff.mp (normalCore_le _)
      rw [a, b] at h1
      exact bt h1
    · exact (core_T 0 1 (by decide)).trans (core_T 0 2 (by decide)).symm
  · intro f
    refine ⟨fun h => ?_, nemb f ?_⟩
    · have h1 : f ⊤ ≤ f ⊥ := h bot_le
      have a : f ⊤ = ⊤ := top_le_iff.mp le_normalClosure
      have b : f ⊥ = ⊥ := le_bot_iff.mp (normalClosure_le_normal (N := ⊥) le_rfl)
      rw [a, b] at h1
      exact bt h1
    · exact (ncl_T 0 1 (by decide)).trans (ncl_T 0 2 (by decide)).symm

/-! ### Exercise 3 -/

/-- x.grp.order.order-isomorphism.03.solution -/
theorem indicator_iso (n : ℕ) :
    (∃ e : Set (Fin n) ≃o (Fin n → Fin 2),
      ∀ (E : Set (Fin n)) (i : Fin n), (i ∈ E → e E i = 1) ∧ (i ∉ E → e E i = 0)) ∧
    Nat.card {p : Set (Fin n) × Set (Fin n) // p.1 ⊆ p.2} = 3 ^ n := by
  classical
  let e : Set (Fin n) ≃o (Fin n → Fin 2) :=
    { toFun := fun E i => if i ∈ E then 1 else 0
      invFun := fun v => {i | v i = 1}
      left_inv := fun E => by
        ext i
        by_cases h : i ∈ E <;> simp [h]
      right_inv := fun v => by
        funext i
        have : ∀ a : Fin 2, (if a = 1 then (1 : Fin 2) else 0) = a := by decide
        simp only [Set.mem_setOf_eq]
        split_ifs with h
        · exact h.symm
        · omega
      map_rel_iff' := by
        intro E F
        constructor
        · intro h i hi
          have := h i
          by_contra hF
          simp only [Equiv.coe_fn_mk, if_pos hi, if_neg hF] at this
          exact absurd this (by decide : ¬ (1 : Fin 2) ≤ 0)
        · intro h i
          simp only [Equiv.coe_fn_mk]
          by_cases hi : i ∈ E
          · rw [if_pos hi, if_pos (h hi)]
          · rw [if_neg hi]; exact Fin.zero_le _ }
  refine ⟨⟨e, fun E i => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩, ?_⟩
  have f1 : {p : Set (Fin n) × Set (Fin n) // p.1 ⊆ p.2} ≃
      {q : (Fin n → Fin 2) × (Fin n → Fin 2) // ∀ i, q.1 i ≤ q.2 i} :=
    Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (fun p => (e.le_iff_le (x := p.1) (y := p.2)).symm)
  have f2 : {q : (Fin n → Fin 2) × (Fin n → Fin 2) // ∀ i, q.1 i ≤ q.2 i} ≃
      (Fin n → {r : Fin 2 × Fin 2 // r.1 ≤ r.2}) :=
    { toFun := fun q i => ⟨(q.1.1 i, q.1.2 i), q.2 i⟩
      invFun := fun g => ⟨(fun i => (g i).1.1, fun i => (g i).1.2), fun i => (g i).2⟩
      left_inv := fun q => rfl
      right_inv := fun g => rfl }
  have c3 : Fintype.card {r : Fin 2 × Fin 2 // r.1 ≤ r.2} = 3 := by decide
  rw [Nat.card_congr (f1.trans f2), Nat.card_eq_fintype_card, Fintype.card_fun, c3, Fintype.card_fin]

/-! ### Exercise 4 -/

private lemma count_mono (k m : ℕ) :
    Nat.card {f : Fin k → Fin m // Monotone f} = (m + k - 1).choose k := by
  classical
  let F : {f : Fin k → Fin m // Monotone f} → Sym (Fin m) k := fun f =>
    ⟨(List.ofFn f.1 : Multiset (Fin m)), by simp⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g h
      have h' : (List.ofFn f.1 : Multiset (Fin m)) = (List.ofFn g.1 : Multiset (Fin m)) :=
        congrArg Subtype.val h
      have p := Multiset.coe_eq_coe.mp h'
      have := p.eq_of_pairwise' f.2.sortedLE_ofFn.pairwise g.2.sortedLE_ofFn.pairwise
      exact Subtype.ext (List.ofFn_injective this)
    · intro s
      let l := s.1.sort (· ≤ ·)
      have hl : l.length = k := by rw [Multiset.length_sort]; exact s.2
      have hs : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      refine ⟨⟨fun i => l.get (Fin.cast hl.symm i), fun i j h => ?_⟩, ?_⟩
      · exact hs.sortedLE.monotone_get (show Fin.cast hl.symm i ≤ Fin.cast hl.symm j from h)
      · apply Subtype.ext
        change (List.ofFn (fun i => l.get (Fin.cast hl.symm i)) : Multiset (Fin m)) = s.1
        have : List.ofFn (fun i => l.get (Fin.cast hl.symm i)) = l := by
          apply List.ext_get
          · simp [hl]
          · intro i h1 h2; simp
        rw [this]
        exact Multiset.sort_eq _ _
  rw [Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]

private lemma count_emb (k m : ℕ) : Nat.card (Fin k ↪o Fin m) = m.choose k := by
  classical
  let F : (Fin k ↪o Fin m) → {s : Finset (Fin m) // s.card = k} := fun f =>
    ⟨Finset.univ.map f.toEmbedding, by simp⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g h
      have h' : Finset.univ.map f.toEmbedding = Finset.univ.map g.toEmbedding :=
        congrArg Subtype.val h
      have hf := Finset.orderEmbOfFin_unique' (F f).2 (f := f) (fun x =>
        Finset.mem_map_of_mem _ (Finset.mem_univ x))
      have hg := Finset.orderEmbOfFin_unique' (F f).2 (f := g) (fun x => by
        change g x ∈ Finset.univ.map f.toEmbedding
        rw [h']; exact Finset.mem_map_of_mem _ (Finset.mem_univ x))
      exact hf.trans hg.symm
    · intro s
      refine ⟨s.1.orderEmbOfFin s.2, Subtype.ext ?_⟩
      exact Finset.map_orderEmbOfFin_univ s.1 s.2
  rw [Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin]

/-- x.grp.order.order-isomorphism.04.solution -/
theorem count_monotone_maps :
    Nat.card {f : Fin 3 → Fin 4 // Monotone f} = 20 ∧
    Nat.card {f : Fin 3 → Fin 4 // ∀ x y, x ≤ y ↔ f x ≤ f y} = 4 ∧
    (∀ k m : ℕ, Nat.card {f : Fin k → Fin m // Monotone f} = (m + k - 1).choose k ∧
      Nat.card {f : Fin k → Fin m // ∀ x y, x ≤ y ↔ f x ≤ f y} = m.choose k) ∧
    Nat.card {f : Fin 3 → Fin 4 // ∀ x y, x = y → f x ≤ f y} = 64 := by
  have emb : ∀ k m : ℕ,
      Nat.card {f : Fin k → Fin m // ∀ x y, x ≤ y ↔ f x ≤ f y} = m.choose k := by
    intro k m
    rw [← count_emb k m]
    refine Nat.card_congr
      { toFun := fun f => OrderEmbedding.ofMapLEIff f.1 (fun a b => (f.2 a b).symm)
        invFun := fun g => ⟨g, fun a b => (g.le_iff_le).symm⟩
        left_inv := fun f => rfl
        right_inv := fun g => by ext; rfl }
  refine ⟨?_, ?_, fun k m => ⟨count_mono k m, emb k m⟩, ?_⟩
  · rw [count_mono]; decide
  · rw [emb]; decide
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv
      (fun f : Fin 3 → Fin 4 => fun x y (h : x = y) => le_of_eq (congrArg f h))),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num

/-! ### Exercise 5 -/

structure Z where val : ℤ

instance : PartialOrder Z where
  le a b := a = b ∨ (0 ≤ a.val ∧ a.val ≤ b.val)
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr ⟨h1.1, le_trans h1.2 h2.2⟩
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · exact h2.symm
    cases a; cases b
    simp only at h1 h2
    congr 1; omega

private def F {P : Type u} (f : P → P) (q : P × P) : P × P := (f q.1, f q.2)

/-- x.grp.order.order-isomorphism.05.solution -/
theorem flaw_is_step_three :
    -- steps (1), (2), (4) and (5) hold in every poset
    (∀ (P : Type u) [PartialOrder P] (f : P → P), Function.Bijective f → Monotone f →
      let R : Set (P × P) := {q | q.1 ≤ q.2}
      let F := fun q : P × P => (f q.1, f q.2)
      Set.MapsTo F R R ∧ Set.InjOn F R ∧
      (∀ x y, f x ≤ f y → (f x, f y) ∈ R) ∧
      (∀ x y x' y', (x', y') ∈ R → F (x', y') = (f x, f y) → x ≤ y)) ∧
    -- step (3) holds when the poset is finite, and then so does the conclusion
    (∀ (P : Type u) [PartialOrder P] [Finite P] (f : P → P), Function.Bijective f → Monotone f →
      let R : Set (P × P) := {q | q.1 ≤ q.2}
      Set.SurjOn (fun q : P × P => (f q.1, f q.2)) R R ∧ ∀ x y, f x ≤ f y → x ≤ y) ∧
    -- step (3) is false for a general set
    (Function.Injective (fun n : ℕ => n + 1) ∧ ¬ Function.Surjective (fun n : ℕ => n + 1)) ∧
    -- and fails for the map F of an infinite poset, where the conclusion is false
    (∃ (P : Type) (_ : PartialOrder P) (f : P → P), Function.Bijective f ∧ Monotone f ∧
      (∃ q : P × P, q.1 ≤ q.2 ∧ ∀ q' : P × P, q'.1 ≤ q'.2 → (f q'.1, f q'.2) ≠ q) ∧
      ¬ ∀ x y, f x ≤ f y → x ≤ y) ∧
    -- the named counterexample: `ℤ`, with `m ≤ n` iff `m = n` or `0 ≤ m ≤ n`, and `n ↦ n + 1`
    ((∀ a b : Z, a ≤ b ↔ a = b ∨ (0 ≤ a.val ∧ a.val ≤ b.val)) ∧
      Function.Surjective Z.val ∧ Function.Injective Z.val ∧
      let f : Z → Z := fun a => ⟨a.val + 1⟩
      Function.Bijective f ∧ Monotone f ∧ (⟨0⟩ : Z) ≤ ⟨1⟩ ∧
      (∀ q' : Z × Z, q'.1 ≤ q'.2 → (f q'.1, f q'.2) ≠ (⟨0⟩, ⟨1⟩)) ∧
      ¬ ∀ x y, f x ≤ f y → x ≤ y) := by
  have step5 : ∀ (P : Type u) [PartialOrder P] (f : P → P), Function.Injective f →
      ∀ x y x' y' : P, x' ≤ y' → (f x', f y') = (f x, f y) → x ≤ y := by
    intro P _ f hf x y x' y' h e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [hf e1, hf e2] at h
    exact h
  have key : let f : Z → Z := fun a => ⟨a.val + 1⟩
      Function.Bijective f ∧ Monotone f ∧ (⟨0⟩ : Z) ≤ ⟨1⟩ ∧
      (∀ q' : Z × Z, q'.1 ≤ q'.2 → (f q'.1, f q'.2) ≠ (⟨0⟩, ⟨1⟩)) ∧
      ¬ ∀ x y, f x ≤ f y → x ≤ y := by
    intro f
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        have := congrArg Z.val h
        cases a; cases b
        simp only [f] at this
        congr 1; omega
      · intro a
        exact ⟨⟨a.val - 1⟩, by cases a; simp [f]⟩
    have mono : Monotone f := by
      intro a b h
      rcases h with rfl | h
      · exact le_rfl
      · exact Or.inr ⟨by change 0 ≤ a.val + 1; omega,
          by change a.val + 1 ≤ b.val + 1; omega⟩
    have h01 : (⟨0⟩ : Z) ≤ ⟨1⟩ := Or.inr ⟨le_rfl, by decide⟩
    have nle : ¬ (⟨-1⟩ : Z) ≤ ⟨0⟩ := by
      rintro (h | h)
      · exact absurd (congrArg Z.val h) (by decide)
      · exact absurd h.1 (by decide)
    refine ⟨bij, mono, h01, fun q hq e => ?_, fun h => nle (h ⟨-1⟩ ⟨0⟩ h01)⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have a1 : q.1 = ⟨-1⟩ := bij.1 (e1.trans rfl)
    have a2 : q.2 = ⟨0⟩ := bij.1 (e2.trans rfl)
    rw [a1, a2] at hq
    exact nle hq
  refine ⟨?_, ?_, ⟨fun a b h => Nat.succ.inj h, fun h => ?_⟩, ?_,
    ⟨fun _ _ => Iff.rfl, fun n => ⟨⟨n⟩, rfl⟩, fun a b h => by cases a; cases b; cases h; rfl, key⟩⟩
  · intro P _ f hf hm R G
    refine ⟨fun q h => hm h, fun a _ b _ h => ?_, fun x y h => h,
      fun x y x' y' h e => step5 P f hf.1 x y x' y' h e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    exact Prod.ext (hf.1 e1) (hf.1 e2)
  · intro P _ _ f hf hm R
    have maps : Set.MapsTo (fun q : P × P => (f q.1, f q.2)) R R := fun q h => hm h
    have inj : Set.InjOn (fun q : P × P => (f q.1, f q.2)) R := by
      intro a _ b _ h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      exact Prod.ext (hf.1 e1) (hf.1 e2)
    have surj := ((Set.toFinite R).injOn_iff_bijOn_of_mapsTo maps).mp inj
    refine ⟨surj.surjOn, fun x y h => ?_⟩
    obtain ⟨⟨x', y'⟩, hq, e⟩ := surj.surjOn (show (f x, f y) ∈ R from h)
    exact step5 P f hf.1 x y x' y' hq e
  · obtain ⟨n, hn⟩ := h 0
    exact Nat.succ_ne_zero n hn
  · obtain ⟨bij, mono, h01, miss, nref⟩ := key
    exact ⟨Z, inferInstance, _, bij, mono, ⟨(⟨0⟩, ⟨1⟩), h01, miss⟩, nref⟩

end Arche.Lessons.Sol.L2.B24
