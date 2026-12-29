import Mathlib
import Arche.Lessons.Astra.ClassificationOrder1.Largest

/-!
Certificates for worked solutions: the exercises on the extension problem.
-/

namespace Arche.Lessons.Sol.L5.B10

open Subgroup

universe u v w

/-! ### Exercise 2 -/

lemma conj_range_normal (N : Type*) [Group N] : (MulAut.conj : N →* MulAut N).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨m, rfl⟩ φ
  refine ⟨φ m, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

/-- x.grp.extensions.extension-problem.02.solution -/
theorem ep02 {N : Type u} {Q : Type v} {G : Type w} [Group N] [Group Q] [Group G]
    (ι : N →* G) (π : G →* Q) (hι : Function.Injective ι) (hex : ι.range = π.ker)
    (κ : G → MulAut N) (hκ : ∀ g n, ι (κ g n) = g * ι n * g⁻¹)
    (g h : G) (hgh : π g = π h) :
    haveI := conj_range_normal N
    ∃ m : N, h = g * ι m ∧
      (∀ n, ι (κ h n) = g * ι (m * n * m⁻¹) * g⁻¹ ∧
        g * ι (m * n * m⁻¹) * g⁻¹ = ι (κ g (m * n * m⁻¹)) ∧
        ι (κ g (m * n * m⁻¹)) = ι (κ g (MulAut.conj m n))) ∧
      (∀ n, κ h n = κ g (MulAut.conj m n)) ∧
      κ h = κ g * MulAut.conj m ∧
      (QuotientGroup.mk (κ h) : MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) =
        QuotientGroup.mk (κ g) := by
  have := conj_range_normal N
  have hm : g⁻¹ * h ∈ ι.range := by
    rw [hex, MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
  obtain ⟨m, hm⟩ := hm
  have hh : h = g * ι m := by rw [hm, mul_inv_cancel_left]
  have h1 : ∀ n, ι (κ h n) = g * ι (m * n * m⁻¹) * g⁻¹ := by
    intro n
    rw [hκ, hh]
    simp only [map_mul, map_inv]
    group
  have h2 : ∀ n, κ h n = κ g (MulAut.conj m n) := by
    intro n
    apply hι
    rw [h1, hκ g, MulAut.conj_apply]
  have h3 : κ h = κ g * MulAut.conj m := by
    ext n
    rw [MulAut.mul_apply, h2]
  refine ⟨m, hh, fun n => ⟨h1 n, (hκ _ _).symm, by rw [MulAut.conj_apply]⟩, h2, h3, ?_⟩
  rw [h3, QuotientGroup.mk_mul]
  have : (QuotientGroup.mk (MulAut.conj m) :
      MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
  rw [this, mul_one]

/-! ### Exercise 3 -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

/-- The pair `(H, K)` is `(N, G/N)` up to isomorphism for a proper non-trivial normal `N`. -/
def Occurs (G : Type*) [Group G] (H K : Type) [Group H] [Group K] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧ N ≠ ⊤ ∧
    Nonempty (N ≃* H) ∧ Nonempty (G ⧸ N ≃* K)

lemma cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  show Nat.card (ZMod n) = n
  exact Nat.card_zmod n

lemma cardV : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma iso_two (H : Type*) [Group H] (h : Nat.card H = 2) : Nonempty (H ≃* C 2) :=
  ⟨mulEquivOfPrimeCardEq (p := 2) h (cardC 2)⟩

lemma iso_V (H : Type*) [Group H] (h : Nat.card H = 4) :
    Nonempty (H ≃* V) ↔ ∀ x : H, x * x = 1 := by
  constructor
  · rintro ⟨e⟩ x
    apply e.injective
    rw [map_mul, map_one]
    exact (show ∀ y : V, y * y = 1 by decide) _
  · intro hx
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have hd : Monoid.exponent H ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => by rw [pow_two, hx])
    have he : Monoid.exponent H = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · have := Monoid.exp_eq_one_iff.mp h1
        have := Nat.card_of_subsingleton (1 : H)
        omega
      · exact h2
    have : IsKleinFour H := ⟨h, he⟩
    have : IsKleinFour V := ⟨cardV, by
      have hd : Monoid.exponent V ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · have := Monoid.exp_eq_one_iff.mp h1
        exact absurd (Subsingleton.elim (α := V) (Multiplicative.ofAdd (1, 0)) 1) (by decide)
      · exact h2⟩
    exact IsKleinFour.nonempty_mulEquiv

lemma iso_four (H : Type*) [Group H] (h : Nat.card H = 4) :
    Nonempty (H ≃* C 4) ↔ ∃ x : H, x * x ≠ 1 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm (Multiplicative.ofAdd 1), fun hc => ?_⟩
    have := congrArg e hc
    rw [map_mul, e.apply_symm_apply, map_one e] at this
    exact absurd this (by decide)
  · rintro ⟨x, hx⟩
    have h4 : orderOf x = 4 := by
      have hd : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [h] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have hp := pow_orderOf_eq_one x
      interval_cases k
      · rw [e, pow_zero, pow_one] at hp
        exact absurd (by rw [hp, one_mul]) hx
      · rw [e, pow_one, pow_two] at hp
        exact absurd hp hx
      · rw [e]; norm_num
    have : IsCyclic H := isCyclic_of_orderOf_eq_card x (by rw [h4, h])
    exact ⟨mulEquivOfCyclicCardEq (by rw [h, cardC])⟩

lemma card_quot {G : Type*} [Group G] (h : Nat.card G = 8) (N : Subgroup G) :
    Nat.card (G ⧸ N) * Nat.card N = 8 := by
  rw [← h]; exact (card_eq_card_quotient_mul_card_subgroup N).symm

lemma card_cases {G : Type*} [Group G] (h : Nat.card G = 8) (N : Subgroup G)
    (h1 : N ≠ ⊥) (h2 : N ≠ ⊤) : Nat.card N = 2 ∨ Nat.card N = 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hd : Nat.card N ∣ 2 ^ 3 := by
    have := card_subgroup_dvd_card N
    rwa [h] at this
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  interval_cases k
  · exact absurd (eq_bot_of_card_eq N (by rw [e]; rfl)) h1
  · exact Or.inl (by rw [e]; rfl)
  · exact Or.inr (by rw [e]; rfl)
  · exact absurd (eq_top_of_card_eq N (by rw [e, h]; rfl)) h2

lemma proper_of_card {G : Type*} [Group G] (h : Nat.card G = 8) (N : Subgroup G)
    (hN : Nat.card N = 2 ∨ Nat.card N = 4) : N ≠ ⊥ ∧ N ≠ ⊤ := by
  constructor
  · rintro rfl
    rw [card_bot] at hN; omega
  · rintro rfl
    rw [card_top, h] at hN; omega

/-- No other pairs than the four types occur in a group of order 8. -/
lemma cover (G : Type*) [Group G] (h : Nat.card G = 8) (N : Subgroup G) [N.Normal]
    (h1 : N ≠ ⊥) (h2 : N ≠ ⊤) :
    (Nonempty (N ≃* C 2) ∧ (Nonempty (G ⧸ N ≃* C 4) ∨ Nonempty (G ⧸ N ≃* V))) ∨
    ((Nonempty (N ≃* C 4) ∨ Nonempty (N ≃* V)) ∧ Nonempty (G ⧸ N ≃* C 2)) := by
  have hq := card_quot h N
  have key : ∀ (H : Type _) [Group H], Nat.card H = 4 →
      Nonempty (H ≃* C 4) ∨ Nonempty (H ≃* V) := by
    intro H _ hH
    by_cases hx : ∀ x : H, x * x = 1
    · exact Or.inr ((iso_V H hH).mpr hx)
    · exact Or.inl ((iso_four H hH).mpr (not_forall.mp hx))
  rcases card_cases h N h1 h2 with e | e
  · rw [e] at hq
    exact Or.inl ⟨iso_two _ e, key _ (by omega)⟩
  · rw [e] at hq
    exact Or.inr ⟨key _ e, iso_two _ (by omega)⟩

lemma two_data {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (h : Nat.card N = 2) :
    ∃ z : G, z ≠ 1 ∧ z * z = 1 ∧ (∀ g : G, g * z = z * g) ∧ ∀ x, x ∈ N ↔ x = 1 ∨ x = z := by
  obtain ⟨y, hy, hu⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h
  have hz : (y : G) ≠ 1 := fun e => hy (Subtype.ext e)
  have mem : ∀ x, x ∈ N ↔ x = 1 ∨ x = y := by
    intro x
    constructor
    · intro hx
      by_cases e : x = 1
      · exact Or.inl e
      · exact Or.inr (congrArg Subtype.val (hu ⟨x, hx⟩ (fun c => e (congrArg Subtype.val c))))
    · rintro (rfl | rfl)
      · exact N.one_mem
      · exact y.2
  refine ⟨y, hz, ?_, ?_, mem⟩
  · rcases (mem _).mp (N.mul_mem y.2 y.2) with e | e
    · exact e
    · exact absurd (mul_eq_left.mp e) hz
  · intro g
    have := (inferInstance : N.Normal).conj_mem _ y.2 g
    rcases (mem _).mp this with e | e
    · exact absurd (conj_eq_one_iff.mp e) hz
    · exact mul_inv_eq_iff_eq_mul.mp e

lemma two_make {G : Type*} [Group G] (z : G) (h1 : z ≠ 1) (h2 : z * z = 1)
    (hc : ∀ g : G, g * z = z * g) :
    ∃ (N : Subgroup G) (_ : N.Normal), Nat.card N = 2 ∧ ∀ x, x ∈ N ↔ x = 1 ∨ x = z := by
  have hinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right h2
  let N : Subgroup G :=
    { carrier := {x | x = 1 ∨ x = z}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [hinv] }
  have mem : ∀ x, x ∈ N ↔ x = 1 ∨ x = z := fun x => Iff.rfl
  have hn : N.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases (mem x).mp hx with rfl | rfl
    · rw [mul_one, mul_inv_cancel]; exact N.one_mem
    · rw [hc g, mul_inv_cancel_right]; exact hx
  refine ⟨N, hn, ?_, mem⟩
  rw [Nat.card_eq_two_iff' (1 : N)]
  refine ⟨⟨z, Or.inr rfl⟩, fun e => h1 (congrArg Subtype.val e), ?_⟩
  rintro ⟨y, rfl | rfl⟩ hy
  · exact absurd rfl hy
  · rfl

section
variable (G : Type*) [Group G]

lemma occ_C2V (h : Nat.card G = 8) : Occurs G (C 2) V ↔
    ∃ z : G, z ≠ 1 ∧ z * z = 1 ∧ (∀ g : G, g * z = z * g) ∧ ∀ g : G, g * g = 1 ∨ g * g = z := by
  constructor
  · rintro ⟨N, hn, h1, h2, ⟨e⟩, he⟩
    have hN : Nat.card N = 2 := (Nat.card_congr e.toEquiv).trans (cardC 2)
    have hq := card_quot h N
    rw [hN] at hq
    obtain ⟨z, z1, z2, zc, mem⟩ := two_data N hN
    refine ⟨z, z1, z2, zc, fun g => (mem _).mp ?_⟩
    have := (iso_V (G ⧸ N) (by omega)).mp he (QuotientGroup.mk g)
    rwa [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at this
  · rintro ⟨z, z1, z2, zc, hs⟩
    obtain ⟨N, hn, hN, mem⟩ := two_make z z1 z2 zc
    have hq := card_quot h N
    rw [hN] at hq
    obtain ⟨p1, p2⟩ := proper_of_card h N (Or.inl hN)
    refine ⟨N, hn, p1, p2, iso_two _ hN, (iso_V _ (by omega)).mpr fun x => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact (mem _).mpr (hs g)

lemma occ_C2C4 (h : Nat.card G = 8) : Occurs G (C 2) (C 4) ↔
    ∃ z : G, z ≠ 1 ∧ z * z = 1 ∧ (∀ g : G, g * z = z * g) ∧ ∃ g : G, g * g ≠ 1 ∧ g * g ≠ z := by
  constructor
  · rintro ⟨N, hn, h1, h2, ⟨e⟩, he⟩
    have hN : Nat.card N = 2 := (Nat.card_congr e.toEquiv).trans (cardC 2)
    have hq := card_quot h N
    rw [hN] at hq
    obtain ⟨z, z1, z2, zc, mem⟩ := two_data N hN
    obtain ⟨x, hx⟩ := (iso_four (G ⧸ N) (by omega)).mp he
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_mul, Ne, QuotientGroup.eq_one_iff, mem, not_or] at hx
    exact ⟨z, z1, z2, zc, g, hx⟩
  · rintro ⟨z, z1, z2, zc, g, hg⟩
    obtain ⟨N, hn, hN, mem⟩ := two_make z z1 z2 zc
    have hq := card_quot h N
    rw [hN] at hq
    obtain ⟨p1, p2⟩ := proper_of_card h N (Or.inl hN)
    refine ⟨N, hn, p1, p2, iso_two _ hN, (iso_four _ (by omega)).mpr ⟨QuotientGroup.mk g, ?_⟩⟩
    rw [← QuotientGroup.mk_mul, Ne, QuotientGroup.eq_one_iff, mem, not_or]
    exact hg

lemma occ_C4C2 (h : Nat.card G = 8) : Occurs G (C 4) (C 2) ↔
    ∃ x : G, x * x ≠ 1 ∧ x ^ 4 = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  constructor
  · rintro ⟨N, hn, h1, h2, he, ⟨e⟩⟩
    obtain ⟨f⟩ := he
    have hN : Nat.card N = 4 := (Nat.card_congr f.toEquiv).trans (cardC 4)
    obtain ⟨x, hx⟩ := (iso_four N hN).mp ⟨f⟩
    refine ⟨x, fun c => hx (Subtype.ext c), ?_⟩
    have := pow_card_eq_one' (G := N) (x := x)
    rw [hN] at this
    exact congrArg Subtype.val this
  · rintro ⟨x, hx, h4⟩
    have ho : orderOf x = 4 := by
      have hd : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have hp := pow_orderOf_eq_one x
      interval_cases k
      · rw [e, pow_zero, pow_one] at hp
        exact absurd (by rw [hp, one_mul]) hx
      · rw [e, pow_one, pow_two] at hp
        exact absurd hp hx
      · rw [e]; norm_num
    have hN : Nat.card (zpowers x) = 4 := by rw [Nat.card_zpowers, ho]
    have hq := card_quot h (zpowers x)
    rw [hN] at hq
    have hi : (zpowers x).index = 2 := by
      show Nat.card (G ⧸ zpowers x) = 2
      omega
    have hn : (zpowers x).Normal := normal_of_index_eq_two hi
    obtain ⟨p1, p2⟩ := proper_of_card h _ (Or.inr hN)
    refine ⟨zpowers x, hn, p1, p2, (iso_four _ hN).mpr ⟨⟨x, mem_zpowers x⟩, fun c => ?_⟩,
      iso_two _ (by omega)⟩
    exact hx (congrArg Subtype.val c)

lemma occ_VC2 (h : Nat.card G = 8) : Occurs G V (C 2) ↔
    ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a * a = 1 ∧ b * b = 1 ∧ a * b = b * a := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  constructor
  · rintro ⟨N, hn, h1, h2, ⟨f⟩, _⟩
    have hN : Nat.card N = 4 := (Nat.card_congr f.toEquiv).trans cardV
    have sq := (iso_V N hN).mp ⟨f⟩
    let a : N := f.symm (Multiplicative.ofAdd (1, 0))
    let b : N := f.symm (Multiplicative.ofAdd (0, 1))
    have ne : ∀ u v : V, u ≠ v → (f.symm u : G) ≠ (f.symm v : G) :=
      fun u v huv c => huv (f.symm.injective (Subtype.ext c))
    have one : ((f.symm 1 : N) : G) = 1 := by rw [map_one]; rfl
    have sq' : ∀ y : N, (y : G) * y = 1 := fun y => congrArg Subtype.val (sq y)
    have com : ∀ u v : N, (u : G) * v = v * u := by
      intro u v
      have hu : (u : G)⁻¹ = u := inv_eq_of_mul_eq_one_right (sq' u)
      have hv : (v : G)⁻¹ = v := inv_eq_of_mul_eq_one_right (sq' v)
      have huv : ((u : G) * v)⁻¹ = u * v := inv_eq_of_mul_eq_one_right (sq' (u * v))
      rw [mul_inv_rev, hu, hv] at huv
      exact huv.symm
    refine ⟨a, b, ?_, ?_, ne _ _ (by decide), sq' a, sq' b, com a b⟩
    · rw [← one]; exact ne _ _ (by decide)
    · rw [← one]; exact ne _ _ (by decide)
  · rintro ⟨a, b, a1, b1, ab, a2, b2, c⟩
    have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right a2
    have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_right b2
    have aab : a * (a * b) = b := by rw [← mul_assoc, a2, one_mul]
    have bab : b * (a * b) = a := by rw [c, ← mul_assoc, b2, one_mul]
    have aba : a * b * a = b := by rw [c, mul_assoc, a2, mul_one]
    have abb : a * b * b = a := by rw [mul_assoc, b2, mul_one]
    have abab : a * b * (a * b) = 1 := by rw [← mul_assoc, aba, b2]
    have ba : b * a = a * b := c.symm
    let N : Subgroup G :=
      { carrier := {x | x = 1 ∨ x = a ∨ x = b ∨ x = a * b}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, one_mul, mul_one, a2, b2, aab, bab, aba, abb, abab, ba,
              true_or, or_true]
        inv_mem' := by
          rintro x (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, mul_inv_rev, inv_one, ha, hb, ba, true_or, or_true] }
    have mem : ∀ x, x ∈ N ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := fun x => Iff.rfl
    have ab1 : a * b ≠ 1 := fun e => ab (by
      have := congrArg (a * ·) e
      simp only [aab, mul_one] at this
      exact this.symm)
    have aba' : a * b ≠ a := fun e => b1 (mul_eq_left.mp e)
    have abb' : a * b ≠ b := fun e => a1 (mul_eq_right.mp e)
    have hN : Nat.card N = 4 := by
      classical
      have e : (N : Set G) = (({1, a, b, a * b} : Finset G) : Set G) := by
        ext x
        rw [SetLike.mem_coe, mem]
        simp
      change Nat.card (N : Set G) = 4
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using abb'.symm
      · simp [ab, aba'.symm]
      · simp [a1.symm, b1.symm, ab1.symm]
    have sq : ∀ x : N, x * x = 1 := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change x * x = 1
      rcases (mem x).mp hx with rfl | rfl | rfl | rfl
      · rw [one_mul]
      · exact a2
      · exact b2
      · exact abab
    have hq := card_quot h N
    rw [hN] at hq
    have hi : N.index = 2 := by
      show Nat.card (G ⧸ N) = 2
      omega
    have hn : N.Normal := normal_of_index_eq_two hi
    obtain ⟨p1, p2⟩ := proper_of_card h _ (Or.inr hN)
    exact ⟨N, hn, p1, p2, (iso_V _ hN).mpr sq, iso_two _ (by omega)⟩

/-- Which of the four types of pair occur. -/
def Table (c2c4 c2v c4c2 vc2 : Prop) : Prop :=
  (Occurs G (C 2) (C 4) ↔ c2c4) ∧ (Occurs G (C 2) V ↔ c2v) ∧
  (Occurs G (C 4) (C 2) ↔ c4c2) ∧ (Occurs G V (C 2) ↔ vc2)

end

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- x.grp.extensions.extension-problem.03.solution -/
theorem ep03 :
    (∀ (G : Type) [Group G], Nat.card G = 8 →
      Arche.Lessons.Astra.ClassificationOrder1.Models.Classification G) ∧
    (∀ (G : Type) [Group G], Nat.card G = 8 → ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → N ≠ ⊤ →
      (Nonempty (N ≃* C 2) ∧ (Nonempty (G ⧸ N ≃* C 4) ∨ Nonempty (G ⧸ N ≃* V))) ∨
      ((Nonempty (N ≃* C 4) ∨ Nonempty (N ≃* V)) ∧ Nonempty (G ⧸ N ≃* C 2))) ∧
    Table (C 8) True False True False ∧
    Table (C 4 × C 2) True True True True ∧
    Table (C 2 × C 2 × C 2) False True False True ∧
    Table (DihedralGroup 4) False True True True ∧
    Table (QuaternionGroup 2) False True True False := by
  have n1 : Nat.card (C 8) = 8 := cardC 8
  have n2 : Nat.card (C 4 × C 2) = 8 := by rw [Nat.card_prod, cardC, cardC]
  have n3 : Nat.card (C 2 × C 2 × C 2) = 8 := by rw [Nat.card_prod, Nat.card_prod, cardC]
  have n4 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have n5 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨fun G _ h => Arche.Lessons.Astra.ClassificationOrder1.Largest.certificate h,
    fun G _ h N _ h1 h2 => cover G h N h1 h2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold Table
    first
      | rw [occ_C2C4 _ n1, occ_C2V _ n1, occ_C4C2 _ n1, occ_VC2 _ n1]
      | rw [occ_C2C4 _ n2, occ_C2V _ n2, occ_C4C2 _ n2, occ_VC2 _ n2]
      | rw [occ_C2C4 _ n3, occ_C2V _ n3, occ_C4C2 _ n3, occ_VC2 _ n3]
      | rw [occ_C2C4 _ n4, occ_C2V _ n4, occ_C4C2 _ n4, occ_VC2 _ n4]
      | rw [occ_C2C4 _ n5, occ_C2V _ n5, occ_C4C2 _ n5, occ_VC2 _ n5]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals first
      | (refine iff_of_true ?_ trivial; decide)
      | (refine iff_of_false ?_ id; decide)

/-! ### Exercise 4 -/

def i39 : ZMod 3 →+ ZMod 9 :=
  AddMonoidHom.mk' (fun x => 3 * (x.val : ZMod 9)) (by decide)

def p93 : ZMod 9 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toAddMonoidHom

lemma hom_zmod {n : ℕ} [NeZero n] (θ : ZMod n →+ ZMod n) (x : ZMod n) : θ x = x * θ 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

/-- x.grp.extensions.extension-problem.04.solution -/
theorem ep04 :
    (Function.Injective i39 ∧ Function.Surjective p93 ∧ i39.range = p93.ker) ∧
    (∀ θ : ZMod 9 →+ ZMod 9, (θ.comp i39 = i39 ∧ p93.comp θ = p93) ↔
      ((∀ x, θ x = x) ∨ (∀ x, θ x = 4 * x) ∨ (∀ x, θ x = 7 * x))) ∧
    (∃ θ₁ θ₄ θ₇ : ZMod 9 →+ ZMod 9, (∀ x, θ₁ x = x) ∧ (∀ x, θ₄ x = 4 * x) ∧
      (∀ x, θ₇ x = 7 * x) ∧ θ₁ ≠ θ₄ ∧ θ₁ ≠ θ₇ ∧ θ₄ ≠ θ₇) ∧
    Nat.card {θ : ZMod 9 →+ ZMod 9 // θ.comp i39 = i39 ∧ p93.comp θ = p93} = 3 ∧
    Nat.card (ZMod 3 →+ ZMod 3) = 3 ∧
    (∀ f : ZMod 3 →+ ZMod 3, (∀ n, f n = 0) ∨ (∀ n, f n = n) ∨ (∀ n, f n = 2 * n)) ∧
    (∀ θ : ZMod 9 →+ ZMod 9, θ.comp i39 = i39 → p93.comp θ = p93 →
      Function.Bijective θ ∧ ∃ k : ℕ, k < 3 ∧
        ∀ x, θ x = x + 3 * (k : ZMod 9) * x ∧ θ x = x + i39 ((k : ZMod 3) * p93 x)) := by
  have crit : ∀ u : ZMod 9, ((∀ n, i39 n * u = i39 n) ∧ (∀ x, p93 (x * u) = p93 x)) ↔
      (u = 1 ∨ u = 4 ∨ u = 7) := by decide
  have cond : ∀ θ : ZMod 9 →+ ZMod 9, (θ.comp i39 = i39 ∧ p93.comp θ = p93) ↔
      (θ 1 = 1 ∨ θ 1 = 4 ∨ θ 1 = 7) := by
    intro θ
    rw [← crit, DFunLike.ext_iff, DFunLike.ext_iff]
    simp only [AddMonoidHom.comp_apply, hom_zmod θ (i39 _)]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, fun x => by rw [← hom_zmod]; exact b x⟩
    · rintro ⟨a, b⟩
      exact ⟨a, fun x => by rw [hom_zmod θ x]; exact b x⟩
  have all : ∀ θ : ZMod 9 →+ ZMod 9, ∀ u, θ 1 = u ↔ ∀ x, θ x = u * x := by
    intro θ u
    constructor
    · rintro rfl x
      rw [hom_zmod θ x, mul_comm]
    · intro h
      rw [h, mul_one]
  have iff1 : ∀ θ : ZMod 9 →+ ZMod 9, (θ.comp i39 = i39 ∧ p93.comp θ = p93) ↔
      ((∀ x, θ x = x) ∨ (∀ x, θ x = 4 * x) ∨ (∀ x, θ x = 7 * x)) := by
    intro θ
    rw [cond, all θ 1, all θ 4, all θ 7]
    simp only [one_mul]
  have homs : ∃ θ₁ θ₄ θ₇ : ZMod 9 →+ ZMod 9, (∀ x, θ₁ x = x) ∧ (∀ x, θ₄ x = 4 * x) ∧
      (∀ x, θ₇ x = 7 * x) ∧ θ₁ ≠ θ₄ ∧ θ₁ ≠ θ₇ ∧ θ₄ ≠ θ₇ := by
    refine ⟨AddMonoidHom.id _, AddMonoidHom.mulLeft 4, AddMonoidHom.mulLeft 7,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;>
    · intro h
      exact absurd (DFunLike.congr_fun h 1) (by decide)
  have f3 : ∀ f : ZMod 3 →+ ZMod 3, ∀ n, f n = f 1 * n := fun f n => by
    rw [hom_zmod f n, mul_comm]
  refine ⟨⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_⟩,
    iff1, homs, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    revert x; decide
  · let F : {θ : ZMod 9 →+ ZMod 9 // θ.comp i39 = i39 ∧ p93.comp θ = p93} →
        {u : ZMod 9 // u = 1 ∨ u = 4 ∨ u = 7} := fun θ => ⟨θ.1 1, (cond θ.1).mp θ.2⟩
    have e : Function.Bijective F := by
      refine ⟨fun a b h => Subtype.ext (DFunLike.ext _ _ fun x => ?_), fun u => ?_⟩
      · have h' : a.1 1 = b.1 1 := congrArg Subtype.val h
        rw [hom_zmod a.1, hom_zmod b.1, h']
      · have v : (AddMonoidHom.mulRight u.1) 1 = u.1 := one_mul _
        exact ⟨⟨AddMonoidHom.mulRight u.1, (cond _).mpr (by rw [v]; exact u.2)⟩, Subtype.ext v⟩
    rw [Nat.card_eq_of_bijective F e, Nat.card_eq_fintype_card]
    rfl
  · have e : Function.Bijective (fun f : ZMod 3 →+ ZMod 3 => f 1) := by
      refine ⟨fun f g h => DFunLike.ext _ _ fun n => ?_, fun u => ⟨AddMonoidHom.mulLeft u, ?_⟩⟩
      · rw [f3 f, f3 g]; exact congrArg (· * n) h
      · exact mul_one u
    rw [Nat.card_eq_of_bijective _ e, Nat.card_zmod]
  · intro f
    have : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    rcases this (f 1) with h | h | h
    · exact Or.inl fun n => by rw [f3, h, zero_mul]
    · exact Or.inr (Or.inl fun n => by rw [f3, h, one_mul])
    · exact Or.inr (Or.inr fun n => by rw [f3, h])
  · intro θ h1 h2
    have hu := (cond θ).mp ⟨h1, h2⟩
    have key : ∀ u : ZMod 9, (u = 1 ∨ u = 4 ∨ u = 7) →
        Function.Bijective (fun x : ZMod 9 => x * u) ∧ ∃ k : Fin 3,
          ∀ x : ZMod 9, x * u = x + 3 * ((k : ℕ) : ZMod 9) * x ∧
            x * u = x + i39 (((k : ℕ) : ZMod 3) * p93 x) := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    obtain ⟨b, k, hk⟩ := key _ hu
    have e : ⇑θ = fun x => x * θ 1 := funext (hom_zmod θ)
    refine ⟨e ▸ b, k, k.2, fun x => ?_⟩
    rw [hom_zmod θ x]
    exact hk x

/-! ### Exercise 5 -/

abbrev D4 := DihedralGroup 4

def iotaFun (s t u : D4) (x : V) : D4 :=
  if x.toAdd = (1, 0) then s else if x.toAdd = (0, 1) then t
  else if x.toAdd = (1, 1) then u else 1

def iota1 : V →* D4 :=
  MonoidHom.mk' (iotaFun (.r 2) (.sr 0) (.sr 2)) (by decide)

def iota2 : V →* D4 :=
  MonoidHom.mk' (iotaFun (.sr 0) (.r 2) (.sr 2)) (by decide)

def parity : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

def piFun : D4 → C 2
  | .r i => Multiplicative.ofAdd (parity i)
  | .sr i => Multiplicative.ofAdd (parity i)

def pi5 : D4 →* C 2 := MonoidHom.mk' piFun (by decide)

def va : V := Multiplicative.ofAdd (1, 0)
def vb : V := Multiplicative.ofAdd (0, 1)
def vc : V := Multiplicative.ofAdd (1, 1)

/-- The same action of `Q` on `N` in two extensions. -/
def SameAction {N Q G G' : Type*} [Group N] [Group Q] [Group G] [Group G']
    (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q) : Prop :=
  ∀ (g : G) (g' : G'), π g = π' g' → ∀ n m m' : N,
    g * ι n * g⁻¹ = ι m → g' * ι' n * g'⁻¹ = ι' m' → m = m'

/-- What is true in Exercise 5: the invariants. -/
lemma inv05 {N Q G G' : Type*} [CommGroup N] [Group Q] [Group G] [Group G']
    (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hι' : Function.Injective ι') (hπ' : Function.Surjective π') (hex' : ι'.range = π'.ker) :
    (∀ θ : G →* G', θ.comp ι = ι' → π'.comp θ = π → SameAction ι π ι' π') ∧
    (∀ θ : G ≃* G', ι.range.map θ.toMonoidHom = ι'.range →
      ∃ (α : N ≃* N) (β : Q ≃* Q), (∀ n, θ (ι n) = ι' (α n)) ∧ (∀ g, π' (θ g) = β (π g)) ∧
        ∀ g n m, g * ι n * g⁻¹ = ι m → θ g * ι' (α n) * (θ g)⁻¹ = ι' (α m)) := by
  refine ⟨?_, ?_⟩
  · intro θ h1 h2 g g' hg n m m' e e'
    have t : ∀ n, θ (ι n) = ι' n := fun n => DFunLike.congr_fun h1 n
    have hk : θ g * g'⁻¹ ∈ ι'.range := by
      rw [hex', MonoidHom.mem_ker, map_mul, map_inv, ← hg]
      rw [show π' (θ g) = π g from DFunLike.congr_fun h2 g, mul_inv_cancel]
    have f : θ g * ι' n * (θ g)⁻¹ = ι' m := by
      have := congrArg θ e
      rwa [map_mul, map_mul, map_inv, t, t] at this
    obtain ⟨k, hk⟩ := hk
    have hg' : θ g = ι' k * g' := by rw [hk, inv_mul_cancel_right]
    rw [hg'] at f
    have : ι' k * g' * ι' n * (ι' k * g')⁻¹ = ι' k * (g' * ι' n * g'⁻¹) * (ι' k)⁻¹ := by group
    rw [this, e', ← map_inv, ← map_mul, ← map_mul, mul_comm k, mul_inv_cancel_right] at f
    exact (hι' f).symm
  · intro θ hθ
    let α : N ≃* N := (MonoidHom.ofInjective hι).trans
      ((θ.subgroupMap ι.range).trans ((MulEquiv.subgroupCongr hθ).trans
        (MonoidHom.ofInjective hι').symm))
    have hα : ∀ n, θ (ι n) = ι' (α n) := by
      intro n
      have : ∀ y : ι'.range, ι' ((MonoidHom.ofInjective hι').symm y) = y := fun y =>
        congrArg Subtype.val ((MonoidHom.ofInjective hι').apply_symm_apply y)
      exact (this ((MulEquiv.subgroupCongr hθ)
        (θ.subgroupMap ι.range (MonoidHom.ofInjective hι n)))).symm
    have hk : π.ker.map θ.toMonoidHom = π'.ker := by rw [← hex, ← hex', hθ]
    let e1 := QuotientGroup.quotientKerEquivOfSurjective π hπ
    let e2 := QuotientGroup.quotientKerEquivOfSurjective π' hπ'
    let β : Q ≃* Q := e1.symm.trans ((QuotientGroup.congr _ _ θ hk).trans e2)
    refine ⟨α, β, hα, fun g => ?_, fun g n m e => ?_⟩
    · have : e1.symm (π g) = QuotientGroup.mk g := by
        rw [MulEquiv.symm_apply_eq]; rfl
      change _ = e2 (QuotientGroup.congr _ _ θ hk (e1.symm (π g)))
      rw [this]
      rfl
    · have := congrArg θ e
      rwa [map_mul, map_mul, map_inv, hα, hα] at this

/-- x.grp.extensions.extension-problem.05.solution -/
theorem ep05 :
    -- the two extensions and the isomorphism of middle groups
    (Function.Injective iota1 ∧ Function.Surjective pi5 ∧ iota1.range = pi5.ker ∧
      Function.Injective iota2 ∧ iota2.range = pi5.ker ∧
      iota1.range.map (MulEquiv.refl D4).toMonoidHom = iota2.range) ∧
    -- the two actions of the non-trivial element
    (pi5 (.r 1) ≠ 1 ∧
      DihedralGroup.r 1 * iota1 va * (DihedralGroup.r 1)⁻¹ = iota1 va ∧
      DihedralGroup.r 1 * iota1 vb * (DihedralGroup.r 1)⁻¹ = iota1 vc ∧
      DihedralGroup.r 1 * iota1 vc * (DihedralGroup.r 1)⁻¹ = iota1 vb ∧
      DihedralGroup.r 1 * iota2 vb * (DihedralGroup.r 1)⁻¹ = iota2 vb ∧
      DihedralGroup.r 1 * iota2 va * (DihedralGroup.r 1)⁻¹ = iota2 vc ∧
      DihedralGroup.r 1 * iota2 vc * (DihedralGroup.r 1)⁻¹ = iota2 va) ∧
    ¬ SameAction iota1 pi5 iota2 pi5 ∧
    -- the statement is false
    ¬ (∀ (N Q G G' : Type) [CommGroup N] [Group Q] [Group G] [Group G']
        (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q),
        Function.Injective ι → Function.Surjective π → ι.range = π.ker →
        Function.Injective ι' → Function.Surjective π' → ι'.range = π'.ker →
        (∃ θ : G ≃* G', ι.range.map θ.toMonoidHom = ι'.range) → SameAction ι π ι' π') ∧
    -- `E'` is the twist of `E` by the swap of `a` and `b`
    (∃ α : V ≃* V, α va = vb ∧ α vb = va ∧ α vc = vc ∧ (∀ n, iota2 n = iota1 (α n))) ∧
    -- what is true: equivalence keeps the action, an isomorphism of middle groups only up to
    -- automorphisms of `N` and `Q`
    (∀ (N Q G G' : Type) [CommGroup N] [Group Q] [Group G] [Group G']
        (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q),
        Function.Injective ι → Function.Surjective π → ι.range = π.ker →
        Function.Injective ι' → Function.Surjective π' → ι'.range = π'.ker →
        (∀ θ : G →* G', θ.comp ι = ι' → π'.comp θ = π → SameAction ι π ι' π') ∧
        (∀ θ : G ≃* G', ι.range.map θ.toMonoidHom = ι'.range →
          ∃ (α : N ≃* N) (β : Q ≃* Q), (∀ n, θ (ι n) = ι' (α n)) ∧ (∀ g, π' (θ g) = β (π g)) ∧
            ∀ g n m, g * ι n * g⁻¹ = ι m →
              θ g * ι' (α n) * (θ g)⁻¹ = ι' (α m))) := by
  have h1 : Function.Injective iota1 := by unfold Function.Injective; decide
  have h2 : Function.Surjective pi5 := by unfold Function.Surjective; decide
  have h3 : iota1.range = pi5.ker := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x; decide
  have h4 : Function.Injective iota2 := by unfold Function.Injective; decide
  have h5 : iota2.range = pi5.ker := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x; decide
  have h6 : iota1.range.map (MulEquiv.refl D4).toMonoidHom = iota2.range := by
    rw [h5, ← h3]
    exact Subgroup.map_id _
  have ns : ¬ SameAction iota1 pi5 iota2 pi5 := by
    intro h
    have := h (.r 1) (.r 1) rfl va va vc (by decide) (by decide)
    exact absurd this (by decide)
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, by decide, ns, ?_, ?_,
    fun N Q G G' _ _ _ _ ι π ι' π' a b c d e f => inv05 ι π ι' π' a b c d e f⟩
  · intro h
    exact ns (h V (C 2) D4 D4 iota1 pi5 iota2 pi5 h1 h2 h3 h4 h2 h5 ⟨MulEquiv.refl _, h6⟩)
  · let s : V → V := fun x => Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
    let α : V ≃* V :=
      { toFun := s
        invFun := s
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact ⟨α, rfl, rfl, rfl, show ∀ n, iota2 n = iota1 (s n) by decide⟩

/-! ### Exercise 6 -/

abbrev S3 := Equiv.Perm (Fin 3)

lemma small_nilpotent (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    Group.IsNilpotent G := by
  have hp : 0 < Nat.card G := Nat.card_pos
  have key : ∀ (p n : ℕ), p.Prime → Nat.card G = p ^ n → Group.IsNilpotent G := by
    intro p n hp e
    have : Fact p.Prime := ⟨hp⟩
    exact (IsPGroup.of_card e).isNilpotent
  interval_cases e : Nat.card G
  · exact key 2 0 Nat.prime_two rfl
  · exact key 2 1 Nat.prime_two rfl
  · exact key 3 1 Nat.prime_three rfl
  · exact key 2 2 Nat.prime_two rfl
  · exact key 5 1 Nat.prime_five rfl

/-- x.grp.extensions.extension-problem.06.solution -/
theorem ep06 :
    (alternatingGroup (Fin 3)).Normal ∧ Nat.card S3 = 6 ∧
    Nonempty (alternatingGroup (Fin 3) ≃* C 3) ∧
    (∀ [(alternatingGroup (Fin 3)).Normal], Nonempty (S3 ⧸ alternatingGroup (Fin 3) ≃* C 2) ∧
      Group.IsNilpotent (S3 ⧸ alternatingGroup (Fin 3))) ∧
    Group.IsNilpotent (alternatingGroup (Fin 3)) ∧
    center S3 = ⊥ ∧ (∀ n, Subgroup.upperCentralSeries S3 n = ⊥) ∧ ¬ Group.IsNilpotent S3 ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 5 → Group.IsNilpotent G) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H), f.ker ≤ center G →
      Group.IsNilpotent H → Group.IsNilpotent G) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G], IsPGroup p G →
      Group.IsNilpotent G) := by
  have hS : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nil : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → Group.IsNilpotent G :=
    fun G _ _ h => small_nilpotent G h
  have hc : center S3 = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_center_iff] at hg
    rw [mem_bot]
    revert hg
    revert g
    decide
  have hu : ∀ n, Subgroup.upperCentralSeries S3 n = ⊥ := by
    intro n
    induction n with
    | zero => exact Subgroup.upperCentralSeries_zero S3
    | succ n ih =>
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_upperCentralSeries_succ_iff] at hx
      rw [← hc, mem_center_iff]
      intro y
      have := hx y
      rw [ih, mem_bot] at this
      exact (commutatorElement_eq_one_iff_mul_comm.mp this).symm
  refine ⟨inferInstance, hS, ?_, ?_, nil _ (by omega), hc, hu, ?_,
    fun G _ _ h => small_nilpotent G h, ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 3) hA (cardC 3)⟩
  · intro _
    have hq : Nat.card (S3 ⧸ alternatingGroup (Fin 3)) = 2 := by
      have this := (card_eq_card_quotient_mul_card_subgroup (alternatingGroup (Fin 3))).symm
      rw [hA] at this
      have : Nat.card (S3 ⧸ alternatingGroup (Fin 3)) * 3 = 6 := this.trans hS
      omega
    exact ⟨iso_two _ hq, nil _ (by omega)⟩
  · intro h
    obtain ⟨n, hn⟩ := h.nilpotent'
    rw [hu n] at hn
    have : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup S3) := by rw [hn]; trivial
    rw [mem_bot] at this
    exact absurd this (by decide)
  · intro G H _ _ f hf hH
    have := hH
    exact isNilpotent_of_ker_le_center f hf
  · intro p _ G _ _ h
    exact h.isNilpotent

/-! ### Exercise 7 -/

/-- x.grp.extensions.extension-problem.07.solution -/
theorem ep07 :
    (∀ (N Q G G' : Type u) [Group N] [Group Q] [Group G] [Group G']
      (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q) (θ : G →* G'),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker →
      Function.Injective ι' → Function.Surjective π' → ι'.range = π'.ker →
      θ.comp ι = ι' → π'.comp θ = π →
      -- C, G, A: injectivity
      (∀ g, θ g = 1 → π g = 1 ∧ ∃ n, g = ι n ∧ ι' n = 1 ∧ n = 1 ∧ g = 1) ∧
      Function.Injective θ ∧
      -- E, I, B, F: surjectivity
      (∀ g' : G', ∃ g, π g = π' g' ∧ π' ((θ g)⁻¹ * g') = (π g)⁻¹ * π' g' ∧
        (π g)⁻¹ * π' g' = 1 ∧ ∃ m, (θ g)⁻¹ * g' = ι' m ∧ g' = θ g * ι' m ∧
          θ g * ι' m = θ g * θ (ι m) ∧ θ g * θ (ι m) = θ (g * ι m)) ∧
      Function.Surjective θ ∧
      -- what line H would do for finite groups
      (Finite G → Finite G' → Nat.card G = Nat.card N * Nat.card Q ∧
        Nat.card G' = Nat.card N * Nat.card Q ∧ Function.Surjective θ)) ∧
    -- line D is false in general
    (∃ (N Q G : Type) (_ : Group N) (_ : Group Q) (_ : Group G) (ι : N →* G) (π : G →* Q),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      ¬ ∀ a b : G, a * b = b * a) ∧
    -- line H needs finiteness
    (∃ f : ℤ →+ ℤ, (∀ x, f x = 2 * x) ∧ Function.Injective f ∧ ¬ Function.Surjective f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N Q G G' _ _ _ _ ι π ι' π' θ hι hπ hex hι' hπ' hex' h1 h2
    have t : ∀ n, θ (ι n) = ι' n := fun n => DFunLike.congr_fun h1 n
    have p : ∀ g, π' (θ g) = π g := fun g => DFunLike.congr_fun h2 g
    have inj : ∀ g, θ g = 1 → π g = 1 ∧ ∃ n, g = ι n ∧ ι' n = 1 ∧ n = 1 ∧ g = 1 := by
      intro g hg
      have a : π g = 1 := by rw [← p, hg, map_one]
      have : g ∈ ι.range := by rw [hex]; exact a
      obtain ⟨n, hn⟩ := this
      have b : ι' n = 1 := by rw [← t, hn, hg]
      have c : n = 1 := hι' (by rw [b, map_one])
      exact ⟨a, n, hn.symm, b, c, by rw [← hn, c, map_one]⟩
    have injective : Function.Injective θ := by
      rw [injective_iff_map_eq_one]
      intro g hg
      obtain ⟨_, _, _, _, _, h⟩ := inj g hg
      exact h
    have sur : ∀ g' : G', ∃ g, π g = π' g' ∧ π' ((θ g)⁻¹ * g') = (π g)⁻¹ * π' g' ∧
        (π g)⁻¹ * π' g' = 1 ∧ ∃ m, (θ g)⁻¹ * g' = ι' m ∧ g' = θ g * ι' m ∧
          θ g * ι' m = θ g * θ (ι m) ∧ θ g * θ (ι m) = θ (g * ι m) := by
      intro g'
      obtain ⟨g, hg⟩ := hπ (π' g')
      have a : π' ((θ g)⁻¹ * g') = (π g)⁻¹ * π' g' := by rw [map_mul, map_inv, p]
      have b : (π g)⁻¹ * π' g' = 1 := by rw [hg, inv_mul_cancel]
      have : (θ g)⁻¹ * g' ∈ ι'.range := by
        rw [hex', MonoidHom.mem_ker, a, b]
      obtain ⟨m, hm⟩ := this
      exact ⟨g, hg, a, b, m, hm.symm, by rw [hm, mul_inv_cancel_left], by rw [t],
        (map_mul _ _ _).symm⟩
    have surjective : Function.Surjective θ := by
      intro g'
      obtain ⟨g, _, _, _, m, _, a, b, c⟩ := sur g'
      exact ⟨g * ι m, by rw [← c, ← b, ← a]⟩
    refine ⟨inj, injective, sur, surjective, fun _ _ => ?_⟩
    have card : ∀ (H : Type u) [Group H] (i : N →* H) (q : H →* Q), Function.Injective i →
        Function.Surjective q → i.range = q.ker → Nat.card H = Nat.card N * Nat.card Q := by
      intro H _ i q hi hq hex
      rw [card_eq_card_quotient_mul_card_subgroup q.ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv, ← hex,
        ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, mul_comm]
    have a := card G ι π hι hπ hex
    have b := card G' ι' π' hι' hπ' hex'
    exact ⟨a, b, ((Nat.bijective_iff_injective_and_card θ).mpr
      ⟨injective, a.trans b.symm⟩).2⟩
  · refine ⟨Equiv.Perm (Fin 3), PUnit, Equiv.Perm (Fin 3), inferInstance, inferInstance,
      inferInstance, MonoidHom.id _, 1, fun _ _ h => h, fun _ => ⟨1, Subsingleton.elim _ _⟩,
      ?_, ?_⟩
    · rw [MonoidHom.ker_one]
      exact MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    · decide
  · refine ⟨AddMonoidHom.mulLeft 2, fun _ => rfl, fun a b h => ?_, fun h => ?_⟩
    · change 2 * a = 2 * b at h
      omega
    · obtain ⟨x, hx⟩ := h 1
      change 2 * x = 1 at hx
      omega

/-! ### Exercise 8 -/

/-- Steps (1) to (4) of `ep08`: in any extension, `(n, q) ↦ ι n * s q` is a bijection for every
set-theoretic section `s`. -/
lemma section_bijective {N Q G : Type*} [Group N] [Group Q] [Group G] (ι : N →* G) (π : G →* Q)
    (hι : Function.Injective ι) (hex : ι.range = π.ker) (s : Q → G) (hs : ∀ q, π (s q) = q) :
    Function.Bijective (fun x : N × Q => ι x.1 * s x.2) := by
  have pι : ∀ n, π (ι n) = 1 := fun n => by
    have : ι n ∈ π.ker := hex ▸ ⟨n, rfl⟩
    exact this
  constructor
  · rintro ⟨n, q⟩ ⟨n', q'⟩ h
    have hq : q = q' := by
      have := congrArg π h
      simpa [pι, hs] using this
    subst hq
    exact Prod.ext (hι (mul_right_cancel h)) rfl
  · intro g
    have : g * (s (π g))⁻¹ ∈ ι.range := by
      rw [hex, MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
    obtain ⟨n, hn⟩ := this
    exact ⟨(n, π g), by simp [hn]⟩

/-- x.grp.extensions.extension-problem.08.solution -/
theorem ep08 :
    -- steps (1) to (5), and what is true in place of (6), for every central extension
    (∀ (N Q G : Type u) [Group N] [Group Q] [Group G] (ι : N →* G) (π : G →* Q),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker → ι.range ≤ center G →
      (∃ s : Q → G, (∀ q, π (s q) = q) ∧ s 1 = 1) ∧
      ∀ s : Q → G, (∀ q, π (s q) = q) →
        Function.Bijective (fun x : N × Q => ι x.1 * s x.2) ∧
        (∀ n n' q q', (ι n * s q) * (ι n' * s q') = ι n * ι n' * s q * s q') ∧
        ∃ f : Q → Q → N, (∀ q q', s q * s q' = ι (f q q') * s (q * q')) ∧
          (∀ n n' q q', (ι n * s q) * (ι n' * s q') =
            ι (n * n' * f q q') * s (q * q')) ∧
          (∀ n n' q q', ((ι n * s q) * (ι n' * s q') = ι (n * n') * s (q * q') ↔ f q q' = 1)) ∧
          -- step (7) is right whenever (6) holds
          ((∀ q q', s q * s q' = s (q * q')) →
            ∃ Φ : N × Q ≃* G, ∀ x, Φ x = ι x.1 * s x.2)) ∧
    -- the witness: step (6) fails and the claim is false
    (∃ (ι : C 2 →* C 4) (π : C 4 →* C 2) (s : C 2 → C 4),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧ ι.range ≤ center (C 4) ∧
      (∀ x, ι x = 1 ∨ ι x = Multiplicative.ofAdd 2) ∧
      (∀ q, π (s q) = q) ∧ s 1 = 1 ∧ s (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 ∧
      s (Multiplicative.ofAdd 1) * s (Multiplicative.ofAdd 1) ≠
        s (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) ∧
      ¬ Nonempty (C 4 ≃* C 2 × C 2)) ∧
    -- steps (1) to (4) for every extension: no centrality
    (∀ (N Q G : Type u) [Group N] [Group Q] [Group G] (ι : N →* G) (π : G →* Q),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker →
      (∃ s : Q → G, (∀ q, π (s q) = q) ∧ s 1 = 1) ∧
      ∀ s : Q → G, (∀ q, π (s q) = q) →
        Function.Bijective (fun x : N × Q => ι x.1 * s x.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N Q G _ _ _ ι π hι hπ hex hcen
    have pι : ∀ n, π (ι n) = 1 := fun n => by
      have : ι n ∈ π.ker := hex ▸ ⟨n, rfl⟩
      exact this
    constructor
    · classical
      choose s hs using hπ
      refine ⟨Function.update s 1 1, fun q => ?_, Function.update_self ..⟩
      by_cases h : q = 1
      · subst h; rw [Function.update_self, map_one]
      · rw [Function.update_of_ne h, hs]
    · intro s hs
      have bij : Function.Bijective (fun x : N × Q => ι x.1 * s x.2) :=
        section_bijective ι π hι hex s hs
      have five : ∀ n n' q q', (ι n * s q) * (ι n' * s q') = ι n * ι n' * s q * s q' := by
        intro n n' q q'
        have c : s q * ι n' = ι n' * s q := mem_center_iff.mp (hcen ⟨n', rfl⟩) (s q)
        rw [mul_assoc (ι n), ← mul_assoc (s q), c]
        simp only [mul_assoc]
      have ex : ∀ q q', ∃ f, s q * s q' = ι f * s (q * q') := by
        intro q q'
        have : s q * s q' * (s (q * q'))⁻¹ ∈ ι.range := by
          rw [hex, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel]
        obtain ⟨f, hf⟩ := this
        exact ⟨f, by rw [hf, inv_mul_cancel_right]⟩
      choose f hf using ex
      have seven : ∀ n n' q q', (ι n * s q) * (ι n' * s q') = ι (n * n' * f q q') * s (q * q') := by
        intro n n' q q'
        rw [five, mul_assoc (ι n * ι n'), hf, map_mul, map_mul]
        simp only [mul_assoc]
      refine ⟨bij, five, f, hf, seven, fun n n' q q' => ?_, fun hom => ?_⟩
      · rw [seven]
        constructor
        · intro h
          exact mul_left_cancel (a := n * n') (by rw [mul_one]; exact hι (mul_right_cancel h))
        · intro h
          rw [h, mul_one]
      · refine ⟨MulEquiv.mk (Equiv.ofBijective _ bij) fun x y => ?_, fun _ => rfl⟩
        change ι (x.1 * y.1) * s (x.2 * y.2) = (ι x.1 * s x.2) * (ι y.1 * s y.2)
        rw [five, mul_assoc (ι x.1 * ι y.1), hom, map_mul]
  · let ι : C 2 →* C 4 :=
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (2 * (x.toAdd.val : ZMod 4))) (by decide)
    let π : C 4 →* C 2 :=
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (parity x.toAdd)) (by decide)
    let s : C 2 → C 4 := fun x => Multiplicative.ofAdd (x.toAdd.val : ZMod 4)
    refine ⟨ι, π, s, by unfold Function.Injective; decide, by unfold Function.Surjective; decide,
      ?_, fun x _ => mem_center_iff.mpr fun g => mul_comm _ _, by decide, by decide, by decide,
      by decide, by decide, ?_⟩
    · ext x
      rw [MonoidHom.mem_range, MonoidHom.mem_ker]
      revert x; decide
    · rintro ⟨e⟩
      have h : ∀ y : C 2 × C 2, y * y = 1 := by decide
      have : (Multiplicative.ofAdd 1 : C 4) * Multiplicative.ofAdd 1 = 1 :=
        e.injective (by rw [map_mul, map_one e, h])
      exact absurd this (by decide)
  · intro N Q G _ _ _ ι π hι hπ hex
    refine ⟨?_, fun s hs => section_bijective ι π hι hex s hs⟩
    classical
    choose s hs using hπ
    refine ⟨Function.update s 1 1, fun q => ?_, Function.update_self ..⟩
    by_cases h : q = 1
    · subst h; rw [Function.update_self, map_one]
    · rw [Function.update_of_ne h, hs]

/-! ### Exercise 9 -/

/-- x.grp.extensions.extension-problem.09.solution -/
theorem ep09 (n : ℕ) (hn : 1 ≤ n) :
    let ι : ℤ →+ ℤ := AddMonoidHom.mulLeft (n : ℤ)
    let π : ℤ →+ ZMod n := Int.castAddHom (ZMod n)
    (Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      Function.Surjective (-π) ∧ ι.range = (-π).ker) ∧
    ((∃ θ : ℤ →+ ℤ, θ.comp ι = ι ∧ (-π).comp θ = π) ↔ n = 1 ∨ n = 2) ∧
    (3 ≤ n → (∀ x, (-π) x = (AddEquiv.neg (ZMod n)) (π x)) ∧
      ι.range.map (AddEquiv.refl ℤ).toAddMonoidHom = ι.range ∧
      ¬ ∃ θ : ℤ →+ ℤ, θ.comp ι = ι ∧ (-π).comp θ = π) := by
  intro ι π
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hs : Function.Surjective π := ZMod.intCast_surjective
  have hr : ι.range = π.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    change (∃ y : ℤ, (n : ℤ) * y = x) ↔ (x : ZMod n) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  have main : (∃ θ : ℤ →+ ℤ, θ.comp ι = ι ∧ (-π).comp θ = π) ↔ n = 1 ∨ n = 2 := by
    have two : n ∣ 2 ↔ n = 1 ∨ n = 2 := Nat.dvd_prime Nat.prime_two
    rw [← two, ← ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨θ, h1, h2⟩
      have k : ∀ x : ℤ, θ x = x * θ 1 := fun x => by
        rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
      have a : θ ((n : ℤ) * 1) = (n : ℤ) * 1 := DFunLike.congr_fun h1 1
      rw [k, mul_one] at a
      have b : θ 1 = 1 := mul_left_cancel₀ hn0 (by rw [a, mul_one])
      have c : -((θ 1 : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := DFunLike.congr_fun h2 1
      rw [b, Int.cast_one] at c
      push_cast
      linear_combination -c
    · intro h
      refine ⟨AddMonoidHom.id ℤ, rfl, ?_⟩
      ext
      change -((1 : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n)
      push_cast at h ⊢
      linear_combination -h
  refine ⟨⟨fun a b h => mul_left_cancel₀ hn0 h, hs, hr, fun y => ?_, ?_⟩, main, fun h3 => ?_⟩
  · obtain ⟨x, hx⟩ := hs (-y)
    exact ⟨x, by rw [AddMonoidHom.neg_apply, hx, neg_neg]⟩
  · rw [hr]
    ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.neg_apply, neg_eq_zero]
  · refine ⟨fun _ => rfl, AddSubgroup.map_id _, fun h => ?_⟩
    have := main.mp h
    omega

end Arche.Lessons.Sol.L5.B10
