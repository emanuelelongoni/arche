import Mathlib
import Arche.Lessons.Astra.ClassificationListUpTo1.Comparison
import Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism
import Arche.Lessons.CertFour.AbFinite.UniqueSubgroup

/-! Certificates for the solutions of `x.tech.ask-for-the-converse`, exercises 7 to 14. -/

namespace Arche.Lessons.Sol.L8.B47

open Equiv Subgroup

universe u

/-! ### 07 -/

abbrev A5 := alternatingGroup (Fin 5)

/-- The five-cycle `(1 2 3 4 5)`, written on `0..4`. -/
def fc : Perm (Fin 5) := finRotate 5
def g1 : Perm (Fin 5) := swap 1 4 * swap 2 3
def g2 : Perm (Fin 5) := swap 1 2 * swap 2 4 * swap 4 3
def dt : A5 := ⟨swap 0 1 * swap 2 3, by rw [Perm.mem_alternatingGroup]; decide⟩
def tc : A5 := ⟨swap 0 1 * swap 1 2, by rw [Perm.mem_alternatingGroup]; decide⟩
def fa : A5 := ⟨fc, by rw [Perm.mem_alternatingGroup]; decide⟩
def reps : Fin 5 → A5 := ![1, dt, tc, fa, fa ^ 2]

lemma a5_cover : ∀ x : A5, ∃ i : Fin 5, ∃ g : A5, g * reps i * g⁻¹ = x := by decide +kernel
lemma a5_distinct : ∀ i j : Fin 5, (∃ g : A5, g * reps i * g⁻¹ = reps j) → i = j := by
  decide +kernel
lemma a5_sizes : ∀ i : Fin 5,
    (Finset.univ.image fun g : A5 => g * reps i * g⁻¹).card = ![1, 15, 20, 12, 12] i := by
  decide +kernel
lemma even_counts :
    (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = 0).card = 1 ∧
    (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {2, 2}).card = 15 ∧
    (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {3}).card = 20 ∧
    (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {5}).card = 24 := by
  decide +kernel
lemma even_types : ∀ s : Perm (Fin 5), Perm.sign s = 1 →
    s.cycleType = 0 ∨ s.cycleType = {2, 2} ∨ s.cycleType = {3} ∨ s.cycleType = {5} := by
  decide +kernel
lemma cent5 : (Finset.univ.filter fun h : Perm (Fin 5) => h * fc = fc * h).card = 5 ∧
    ∀ h : Perm (Fin 5), h * fc = fc * h → (∃ k : Fin 5, h = fc ^ (k : ℕ)) ∧ Perm.sign h = 1 := by
  decide +kernel
lemma conj24 : (Finset.univ.image fun g : Perm (Fin 5) => g * fc * g⁻¹).card = 24 := by
  decide +kernel
lemma sq_odd : ∀ h : Perm (Fin 5), h * fc * h⁻¹ = fc ^ 2 → Perm.sign h = -1 := by
  decide +kernel

lemma isConj_iff_A5 (a b : A5) : IsConj a b ↔ ∃ g : A5, g * a * g⁻¹ = b := isConj_iff

/-- `x.tech.ask-for-the-converse.07.solution` -/
theorem a5Classes :
    (∃ r : Fin 5 → A5, (∀ x, ∃! i, IsConj (r i) x) ∧
      ∀ i, Nat.card {x : A5 // IsConj (r i) x} = ![1, 15, 20, 12, 12] i) ∧
    IsConj fa fa⁻¹ ∧ ¬ IsConj fa (fa ^ 2) ∧
    ((Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = 0).card = 1 ∧
      (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {2, 2}).card = 15 ∧
      (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {3}).card = 20 ∧
      (Finset.univ.filter fun s : Perm (Fin 5) => Perm.sign s = 1 ∧ s.cycleType = {5}).card = 24) ∧
    (∀ s : Perm (Fin 5), Perm.sign s = 1 →
      s.cycleType = 0 ∨ s.cycleType = {2, 2} ∨ s.cycleType = {3} ∨ s.cycleType = {5}) ∧
    Nat.card {g : Perm (Fin 5) // g * fc = fc * g} = 5 ∧
    (Commute (swap 0 1 * swap 2 3 : Perm (Fin 5)) (swap 0 1) ∧
      Commute (swap 0 1 * swap 1 2 : Perm (Fin 5)) (swap 3 4)) ∧
    (Finset.univ.image fun g : Perm (Fin 5) => g * fc * g⁻¹).card = 24 ∧
    (∀ h : Perm (Fin 5), h * fc = fc * h → h ∈ zpowers fc ∧ Perm.sign h = 1) ∧
    (Perm.sign g1 = 1 ∧ g1 * fc * g1⁻¹ = fc⁻¹) ∧
    (Perm.sign g2 = -1 ∧ g2 * fc * g2⁻¹ = fc ^ 2) ∧
    (∀ h : Perm (Fin 5), h * fc * h⁻¹ = fc ^ 2 → Perm.sign h = -1) := by
  refine ⟨⟨reps, fun x => ?_, fun i => ?_⟩, ?_, ?_, even_counts, even_types, ?_,
    ⟨show _ = _ by decide +kernel, show _ = _ by decide +kernel⟩, conj24,
    fun h hh => ?_, by decide +kernel, by decide +kernel, sq_odd⟩
  · obtain ⟨i, hi⟩ := a5_cover x
    refine ⟨i, (isConj_iff_A5 _ _).2 hi, fun j hj => ?_⟩
    have : IsConj (reps j) (reps i) := hj.trans ((isConj_iff_A5 _ _).2 hi).symm
    exact a5_distinct j i ((isConj_iff_A5 _ _).1 this)
  · rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.image fun g : A5 => g * reps i * g⁻¹)
      (fun x => by simp)]
    exact a5_sizes i
  · exact (isConj_iff_A5 _ _).2 (by decide +kernel)
  · rw [isConj_iff_A5]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter fun h : Perm (Fin 5) => h * fc = fc * h) (fun x => by simp)]
    exact cent5.1
  · obtain ⟨⟨k, hk⟩, hs⟩ := cent5.2 h hh
    exact ⟨hk ▸ pow_mem (mem_zpowers fc) _, hs⟩

/-! ### 08 -/

open Arche.Lessons.Astra.ZooPlan1.Statistics (X Y values)

/-- `x.tech.ask-for-the-converse.08.solution` -/
theorem orderStatistics :
    (Nat.card X = 16 ∧ Nat.card Y = 16 ∧ ¬ Nonempty (X ≃* Y) ∧
      (∀ a b : X, a * b = b * a) ∧ (¬ ∀ a b : Y, a * b = b * a) ∧
      ∀ n, Nat.card {x : X // orderOf x = n} = values n ∧
        Nat.card {y : Y // orderOf y = n} = values n) ∧
    (∀ (G H : Type u) [Group G] [Group H] [Finite G] [Finite H],
      Nat.card G ≤ 15 → Nat.card H ≤ 15 →
      (∀ n, Nat.card {x : G // orderOf x = n} = Nat.card {y : H // orderOf y = n}) →
      Nonempty (G ≃* H)) ∧
    (∀ (G H : Type u) [CommGroup G] [CommGroup H] [Finite G] [Finite H],
      (∀ n, Nat.card {x : G // orderOf x = n} = Nat.card {y : H // orderOf y = n}) →
      Nonempty (G ≃* H)) := by
  obtain ⟨_, hX, hY, hne, hc⟩ := Arche.Lessons.Astra.ZooPlan1.Statistics.certificate.{0, 0}
  refine ⟨⟨hX, hY, hne, fun a b => mul_comm a b, ?_, hc⟩, ?_, ?_⟩
  · intro h
    have := h (1, QuaternionGroup.a 1) (1, QuaternionGroup.xa 0)
    revert this
    decide
  · intro G H _ _ _ _ hG hH h
    exact ((Arche.Lessons.Astra.ClassificationListUpTo1.Comparison.certificate.{u, u}.2.1
      G H hG hH).1) h
  · intro G H _ _ _ _ h
    exact ((Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism.certificate G H).out 5 1).1
      (fun n _ => h n)

/-! ### 09 -/

/-- Exactly one subgroup of order `p`, for every prime `p` dividing the order. -/
def OnePerPrime (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃! P : Subgroup G, Nat.card P = p

lemma one_of_all_in {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (x : G)
    (hx : x ^ p = 1) (hx1 : x ≠ 1) (h : ∀ y : G, y ^ p = 1 → ∃ k : Fin p, x ^ (k : ℕ) = y) :
    ∃! P : Subgroup G, Nat.card P = p := by
  have ho : orderOf x = p := orderOf_eq_prime hx hx1
  have hc : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, ho]
  refine ⟨zpowers x, hc, fun P hP => ?_⟩
  refine eq_of_le_of_card_ge (fun y hy => ?_) (by rw [hc, hP])
  have : y ^ p = 1 := by
    have := pow_card_eq_one' (G := P) (x := ⟨y, hy⟩)
    rw [hP] at this
    exact congrArg Subtype.val this
  obtain ⟨k, hk⟩ := h y this
  exact hk ▸ pow_mem (mem_zpowers x) _

lemma two_of {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x y : G)
    (hx : x ^ p = 1) (hx1 : x ≠ 1) (hy : y ^ p = 1) (hy1 : y ≠ 1)
    (h : ∀ k : Fin p, x ^ (k : ℕ) ≠ y) : ¬ ∃! P : Subgroup G, Nat.card P = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨P, _, u⟩
  have hox : orderOf x = p := orderOf_eq_prime hx hx1
  have hoy : orderOf y = p := orderOf_eq_prime hy hy1
  have e : zpowers y = zpowers x :=
    (u (zpowers y) (show Nat.card (zpowers y) = p by rw [Nat.card_zpowers, hoy])).trans
      (u (zpowers x) (show Nat.card (zpowers x) = p by rw [Nat.card_zpowers, hox])).symm
  have m : y ∈ zpowers x := e ▸ mem_zpowers y
  rw [(isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf] at m
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 m
  rw [Finset.mem_range, hox] at hk
  exact h ⟨k, hk⟩ hk'

def Two (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ x y : G, x ^ p = 1 ∧ x ≠ 1 ∧ y ^ p = 1 ∧ y ≠ 1 ∧ ∀ k : Fin p, x ^ (k : ℕ) ≠ y

lemma not_one {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G)
    (h : Two G p) : ¬ OnePerPrime G := by
  obtain ⟨x, y, hx, hx1, hy, hy1, k⟩ := h
  exact fun o => two_of hp x y hx hx1 hy hy1 k (o p hp hd)

lemma transferOne {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : OnePerPrime G) :
    OnePerPrime H := by
  intro p hp hd
  rw [← Nat.card_congr e.toEquiv] at hd
  obtain ⟨P, hP, u⟩ := h p hp hd
  refine ⟨P.map e.toMonoidHom, ?_, fun Q hQ => ?_⟩
  · show Nat.card (P.map e.toMonoidHom) = p
    rw [card_map_of_injective e.injective, hP]
  · have := u (Q.map e.symm.toMonoidHom) (by
      show Nat.card (Q.map e.symm.toMonoidHom) = p
      rw [card_map_of_injective e.symm.injective]; exact hQ)
    rw [← this, map_map]
    have : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by ext; simp
    rw [this, map_id]

lemma two_triples : Two (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) 2 :=
  ⟨Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 1, 0),
    by decide, by decide, by decide, by decide, by decide⟩

open Arche.Lessons.Astra.ClassificationListUpTo1.Shared (M)

lemma list_cases (i : Fin 28) (h : OnePerPrime (M i)) :
    IsCyclic (M i) ∨ i = 13 ∨ i = 23 := by
  open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ in
  have cyc (n : ℕ) : IsCyclic (C n) := inferInstance
  have bad (j : Fin 28) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card (M j)) (t : Two (M j) p)
      (o : OnePerPrime (M j)) : False := not_one hp hd t o
  have hc := Arche.Lessons.Astra.ClassificationListUpTo1.Shared.card
  fin_cases i
  · exact Or.inl (cyc 1)
  · exact Or.inl (cyc 2)
  · exact Or.inl (cyc 3)
  · exact Or.inl (cyc 4)
  · exact (bad 4 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (C 2 × C 2) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inl (cyc 5)
  · exact Or.inl (cyc 6)
  · exact (bad 7 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (Perm (Fin 3)) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inl (cyc 7)
  · exact Or.inl (cyc 8)
  · exact (bad 10 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (C 4 × C 2) 2 by unfold Two; decide +kernel) h).elim
  · exact (bad 11 2 Nat.prime_two (by rw [hc]; decide)
      two_triples h).elim
  · exact (bad 12 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (DihedralGroup 4) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (cyc 9)
  · exact (bad 15 3 Nat.prime_three (by rw [hc]; decide)
      (show Two (C 3 × C 3) 3 by unfold Two; decide +kernel) h).elim
  · exact Or.inl (cyc 10)
  · exact (bad 17 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (DihedralGroup 5) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inl (cyc 11)
  · exact Or.inl (cyc 12)
  · exact (bad 20 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (C 6 × C 2) 2 by unfold Two; decide +kernel) h).elim
  · exact (bad 21 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (alternatingGroup (Fin 4)) 2 by unfold Two; decide +kernel) h).elim
  · exact (bad 22 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (DihedralGroup 6) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (cyc 13)
  · exact Or.inl (cyc 14)
  · exact (bad 26 2 Nat.prime_two (by rw [hc]; decide)
      (show Two (DihedralGroup 7) 2 by unfold Two; decide +kernel) h).elim
  · exact Or.inl (cyc 15)

lemma q8_one : OnePerPrime (QuaternionGroup 2) := by
  intro p hp hd
  have h8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h8] at hd
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd))
  subst this
  exact one_of_all_in (QuaternionGroup.a 2) (by decide) (by decide) (by decide)

lemma dic3_one : OnePerPrime (QuaternionGroup 3) := by
  intro p hp hd
  have h12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h12] at hd
  have : p ∣ 2 ^ 2 * 3 := hd
  rcases (Nat.Prime.dvd_mul hp).1 this with h | h
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
    subst this
    exact one_of_all_in (QuaternionGroup.a 3) (by decide) (by decide) (by decide)
  · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    subst this
    exact one_of_all_in (QuaternionGroup.a 2) (by decide) (by decide) (by decide)

lemma abelian_cyclic (A : Type u) [CommGroup A] [Finite A] (h : OnePerPrime A) : IsCyclic A := by
  have : IsZGroup A := by
    refine ⟨fun p hp P => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    rcases subsingleton_or_nontrivial (P : Subgroup A) with s | n
    · infer_instance
    have hP : IsPGroup p (P : Subgroup A) := P.isPGroup
    have hdP : p ∣ Nat.card (P : Subgroup A) := by
      obtain ⟨k, hk, e⟩ := hP.nontrivial_iff_card.1 n
      exact e ▸ dvd_pow_self p hk.ne'
    obtain ⟨Q, hQ, uq⟩ := h p hp (hdP.trans (card_subgroup_dvd_card _))
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdP
    have one : ∃! R : Subgroup (P : Subgroup A), Nat.card R = p := by
      refine ⟨zpowers y, show Nat.card (zpowers y) = p by rw [Nat.card_zpowers, hy], fun R hR => ?_⟩
      apply map_injective (subtype_injective (P : Subgroup A))
      have a := uq (R.map (P : Subgroup A).subtype)
        (by show Nat.card (R.map _) = p
            rw [card_map_of_injective (subtype_injective _), hR])
      have b := uq ((zpowers y).map (P : Subgroup A).subtype)
        (by show Nat.card ((zpowers y).map _) = p
            rw [card_map_of_injective (subtype_injective _), Nat.card_zpowers, hy])
      rw [a, b]
    exact ((Arche.Lessons.CertFour.AbFinite.UniqueSubgroup.by_element_outside
      (P : Subgroup A) p hp hP).out 2 1).1 one
  infer_instance

lemma ord_two {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (h : (Finset.univ.filter fun x : G => x ^ 2 = 1 ∧ x ≠ 1).card = n) :
    Nat.card {x : G // orderOf x = 2} = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun x : G => x ^ 2 = 1 ∧ x ≠ 1) (fun x => by
      simp [orderOf_eq_prime_iff]), h]

/-- `x.tech.ask-for-the-converse.09.solution` -/
theorem onePerPrime :
    (¬ ∀ (G : Type) [Group G] [Finite G], OnePerPrime G → IsCyclic G) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ OnePerPrime (QuaternionGroup 2) ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ OnePerPrime (QuaternionGroup 3) ∧
      ¬ IsCyclic (QuaternionGroup 3)) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 15 → OnePerPrime G → ¬ IsCyclic G →
      Nonempty (G ≃* QuaternionGroup 2) ∨ Nonempty (G ≃* QuaternionGroup 3)) ∧
    (Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 2} = 3 ∧
      Nat.card {x : Perm (Fin 3) // orderOf x = 2} = 3 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 4) // orderOf x = 2} = 3 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) // orderOf x = 2} = 7 ∧
      Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5) ∧
    (∀ (A : Type u) [CommGroup A] [Finite A], OnePerPrime A → IsCyclic A) := by
  have q8nc : ¬ IsCyclic (QuaternionGroup 2) := by
    intro c
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := QuaternionGroup 2)
    have : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
    have h := orderOf_dvd_of_pow_eq_one (this g)
    rw [hg, Nat.card_eq_fintype_card] at h
    revert h; decide
  have d3nc : ¬ IsCyclic (QuaternionGroup 3) := by
    intro c
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := QuaternionGroup 3)
    have : ∀ x : QuaternionGroup 3, x ^ 4 = 1 ∨ x ^ 6 = 1 := by decide
    have h12 : Fintype.card (QuaternionGroup 3) = 12 := by decide
    rcases this g with h | h <;>
    · have h := orderOf_dvd_of_pow_eq_one h
      rw [hg, Nat.card_eq_fintype_card, h12] at h
      omega
  refine ⟨fun h => q8nc (h _ q8_one), ⟨?_, q8_one, q8nc, ord_two _ (by decide)⟩,
    ⟨?_, dic3_one, d3nc⟩, ?_,
    ⟨ord_two _ (by decide), ord_two _ (by decide), ord_two _ (by decide),
      ord_two _ (by decide), ord_two _ (by decide)⟩, fun A _ _ h => abelian_cyclic A h⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · intro G _ _ hG o nc
    obtain ⟨i, ⟨e⟩⟩ := Arche.Lessons.Astra.ClassificationListUpTo1.Cover.cover hG
    rcases list_cases i (transferOne e o) with c | rfl | rfl
    · exact (nc (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)).elim
    · exact Or.inl ⟨e⟩
    · exact Or.inr ⟨e⟩

/-! ### 10 -/

/-- `x.tech.ask-for-the-converse.10.solution` -/
theorem missingStep (G : Type u) [Group G] [Finite G]
    (h : ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K) :
    (∀ k : ℕ, ∀ x y : G, orderOf x = k → orderOf y = k →
      zpowers x = zpowers y ∧ y ∈ zpowers x) ∧
    (∀ k : ℕ, 0 < k → Nat.card {x : G // orderOf x = k} ≤ k.totient) ∧
    (∀ d : ℕ, 0 < d → Nat.card {x : G // x ^ d = 1} ≤ ∑ k ∈ d.divisors, k.totient) ∧
    (∀ d : ℕ, 0 < d → Nat.card {x : G // x ^ d = 1} ≤ d) ∧
    IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  have same (k : ℕ) (x y : G) (hx : orderOf x = k) (hy : orderOf y = k) :
      zpowers x = zpowers y := h _ _ (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy])
  have le (k : ℕ) (hk : 0 < k) : (Finset.univ.filter fun x : G => orderOf x = k).card ≤ k.totient := by
    by_cases e : ∃ x : G, orderOf x = k
    · obtain ⟨x, hx⟩ := e
      have c : Fintype.card (zpowers x) = k := by
        rw [Fintype.card_zpowers, hx]
      rw [← IsCyclic.card_orderOf_eq_totient (α := zpowers x) (d := k) (by rw [c])]
      refine Finset.card_le_card_of_surjOn (fun z : zpowers x => (z : G)) (fun y hy => ?_)
      rw [Finset.coe_filter] at hy
      have m : y ∈ zpowers x := (same k x y hx hy.2).symm ▸ mem_zpowers y
      exact ⟨⟨y, m⟩, by simpa [orderOf_mk] using hy.2, rfl⟩
    · rw [Finset.filter_eq_empty_iff.2 (fun x _ hx => e ⟨x, hx⟩)]
      simp
  have sum (d : ℕ) (hd : 0 < d) :
      (Finset.univ.filter fun x : G => x ^ d = 1).card ≤ ∑ k ∈ d.divisors, k.totient := by
    have : (Finset.univ.filter fun x : G => x ^ d = 1) ⊆
        d.divisors.biUnion fun k => Finset.univ.filter fun x : G => orderOf x = k := by
      intro x hx
      rw [Finset.mem_filter] at hx
      simp [orderOf_dvd_of_pow_eq_one hx.2, hd.ne']
    refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun k hk => le k (Nat.pos_of_mem_divisors hk)
  have card (p : G → Prop) [DecidablePred p] :
      Nat.card {x : G // p x} = (Finset.univ.filter p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun k x y hx hy => ⟨same k x y hx hy, (same k x y hx hy).symm ▸ mem_zpowers y⟩,
    fun k hk => by rw [card]; exact le k hk, fun d hd => by rw [card]; exact sum d hd,
    fun d hd => by rw [card]; exact (sum d hd).trans_eq (Nat.sum_totient d), ?_⟩
  exact isCyclic_of_card_pow_eq_one_le fun d hd => (sum d hd).trans_eq (Nat.sum_totient d)

/-! ### 11 -/

lemma cyclic_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) (hm : q % p ≠ 1)
    (G : Type u) [Group G] [Finite G] (hG : Nat.card G = p * q) : IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have sq : Squarefree (Nat.card G) := by
    rw [hG, Nat.squarefree_mul_iff]
    exact ⟨(Nat.coprime_primes hp hq).2 pq.ne, hp.squarefree, hq.squarefree⟩
  have : IsZGroup G := IsZGroup.of_squarefree sq
  have normal (r : ℕ) [Fact r.Prime] (P : Sylow r G) : (P : Subgroup G).Normal := by
    have r' : r.Prime := Fact.out
    by_cases hr : r ∣ Nat.card G
    swap
    · have : (P : Subgroup G) = ⊥ := by
        by_contra ne
        have : Nontrivial (P : Subgroup G) := (nontrivial_iff_ne_bot _).2 ne
        obtain ⟨k, hk, e⟩ := P.isPGroup.nontrivial_iff_card.1 this
        exact hr ((dvd_pow_self r hk.ne').trans (e ▸ card_subgroup_dvd_card _))
      rw [this]; infer_instance
    have one : Nat.card (Sylow r G) = 1 := by
      have m := card_sylow_modEq_one r G
      have d := P.card_dvd_index
      have idx := (P : Subgroup G).card_mul_index
      have cP : Nat.card (P : Subgroup G) = r ^ (Nat.card G).factorization r :=
        P.card_eq_multiplicity
      rw [hG] at hr
      rcases (Nat.Prime.dvd_mul r').1 hr with h | h
      · have : r = p := (Nat.prime_dvd_prime_iff_eq r' hp).1 h
        subst this
        have f : (Nat.card G).factorization r = 1 := by
          rw [hG, Nat.factorization_mul r'.ne_zero hq.ne_zero]
          simp [r'.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            (fun c => pq.ne ((Nat.prime_dvd_prime_iff_eq r' hq).1 c))]
        rw [cP, f, pow_one, hG] at idx
        rw [Nat.eq_of_mul_eq_mul_left r'.pos idx] at d
        rcases (Nat.dvd_prime hq).1 d with h1 | h1
        · exact h1
        · rw [h1] at m
          exact (hm (by rw [Nat.ModEq, Nat.mod_eq_of_lt r'.one_lt] at m; exact m)).elim
      · have : r = q := (Nat.prime_dvd_prime_iff_eq r' hq).1 h
        subst this
        have f : (Nat.card G).factorization r = 1 := by
          rw [hG, Nat.factorization_mul hp.ne_zero r'.ne_zero]
          simp [r'.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            (fun c => pq.ne' ((Nat.prime_dvd_prime_iff_eq r' hp).1 c))]
        rw [cP, f, pow_one, hG, mul_comm p] at idx
        rw [Nat.eq_of_mul_eq_mul_left r'.pos idx] at d
        rcases (Nat.dvd_prime hp).1 d with h1 | h1
        · exact h1
        · rw [h1, Nat.ModEq, Nat.mod_eq_of_lt pq, Nat.mod_eq_of_lt r'.one_lt] at m
          exact (hp.one_lt.ne' m).elim
    have : Subsingleton (Sylow r G) := (Nat.card_eq_one_iff_unique.1 one).1
    exact P.normal_of_subsingleton
  have : Group.IsNilpotent G :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).2 (fun r hr P => by have := hr; exact normal r P)
  infer_instance

lemma noncomm_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : q % p = 1) :
    ∃ (G : Type) (_ : Group G), Nat.card G = p * q ∧ ∃ a b : G, a * b ≠ b * a := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hd : p ∣ Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card_units]
    have := Nat.div_add_mod q p
    exact ⟨q / p, by omega⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card p hd
  let α : MulAut (Multiplicative (ZMod q)) :=
    AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod q) t)
  have app (k : ℕ) (x : ZMod q) :
      (α ^ k) (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((t : ZMod q) ^ k * x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MulAut.mul_apply,
        show α (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((t : ZMod q) * x) from rfl, ih,
        pow_succ, mul_assoc]
  have αp : α ^ p = 1 := by
    apply MulEquiv.ext
    intro x
    have e := app p x.toAdd
    have : (t : ZMod q) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← ht, pow_orderOf_eq_one, Units.val_one]
    rw [this, one_mul] at e
    exact e
  let f : ZMod p →+ Additive (MulAut (Multiplicative (ZMod q))) :=
    ZMod.lift p ⟨zmultiplesHom _ (Additive.ofMul α), by
      show ((p : ℤ)) • Additive.ofMul α = 0
      rw [natCast_zsmul, ← ofMul_pow, αp, ofMul_one]⟩
  let φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) :=
    AddMonoidHom.toMultiplicativeLeft f
  have φ1 : φ (Multiplicative.ofAdd 1) = α := by
    have : f ((1 : ℤ) : ZMod p) = Additive.ofMul α := by
      simp only [f, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
    rw [Int.cast_one] at this
    exact congrArg Additive.toMul this
  refine ⟨Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p), inferInstance, ?_,
    SemidirectProduct.inr (Multiplicative.ofAdd 1),
    SemidirectProduct.inl (Multiplicative.ofAdd 1), fun c => ?_⟩
  · rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod, mul_comm]
  · have l := congrArg SemidirectProduct.left c
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_mul,
      mul_one] at l
    rw [φ1] at l
    have : (t : ZMod q) * 1 = 1 := congrArg Multiplicative.toAdd l
    rw [mul_one, Units.val_eq_one] at this
    rw [this, orderOf_one] at ht
    exact hp.one_lt.ne ht

/-- `x.tech.ask-for-the-converse.11.solution` -/
theorem orderPQ :
    (∀ p q : ℕ, (p, q) ∈ [(2, 3), (2, 5), (3, 7), (5, 11)] →
      ∃ (G : Type) (_ : Group G), Nat.card G = p * q ∧ ∃ a b : G, a * b ≠ b * a) ∧
    (∀ p q : ℕ, (p, q) ∈ [(3, 5), (5, 7)] → ∀ (G : Type u) [Group G], Nat.card G = p * q →
      IsCyclic G ∧ ∀ a b : G, a * b = b * a) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ((∀ (G : Type) [Group G], Nat.card G = p * q → ∀ a b : G, a * b = b * a) ↔ q % p ≠ 1)) ∧
    -- the choices of `t` for the pairs `(3, 7)` and `(5, 11)`
    ((2 : ZMod 7) ^ 3 = 1 ∧ (2 : ZMod 7) ≠ 1 ∧ (3 : ZMod 11) ^ 5 = 1 ∧ (3 : ZMod 11) ≠ 1) := by
  have dir (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p < q) (hm : q % p ≠ 1)
      (G : Type u) [Group G] (hG : Nat.card G = p * q) :
      IsCyclic G ∧ ∀ a b : G, a * b = b * a := by
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    have c := cyclic_pq hp hq pq hm G hG
    exact ⟨c, fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b⟩
  refine ⟨fun p q h => ?_, fun p q h G _ hG => ?_, fun p q hp hq pq => ⟨fun h hm => ?_, fun hm G _ hG => ?_⟩,
    by decide⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact noncomm_pq (by norm_num) (by norm_num) (by norm_num)
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact dir _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) G hG
  · obtain ⟨G, _, c, a, b, ne⟩ := noncomm_pq hp hq hm
    exact ne (h G c a b)
  · have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    have c := cyclic_pq hp hq pq hm G hG
    exact fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b

/-! ### 12 -/

lemma comm_in {G : Type*} [Group G] (h : ∀ H : Subgroup G, H.Normal) (x y : G) :
    x * y * x⁻¹ * y⁻¹ ∈ zpowers x ⊓ zpowers y := by
  refine ⟨show _ ∈ zpowers x from ?_, show _ ∈ zpowers y from ?_⟩
  · have := (h (zpowers x)).conj_mem x⁻¹ (inv_mem (mem_zpowers x)) y
    have := mul_mem (mem_zpowers x) this
    simpa [mul_assoc] using this
  · have := (h (zpowers y)).conj_mem y (mem_zpowers y) x
    exact mul_mem this (inv_mem (mem_zpowers y))

lemma commute_of {G : Type*} [Group G] {x y : G} (h : x * y * x⁻¹ * y⁻¹ = 1) : x * y = y * x := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- `x.tech.ask-for-the-converse.12.solution` -/
theorem flaw :
    ((∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
      ∃ x y : QuaternionGroup 2,
        x * y * x⁻¹ * y⁻¹ ∈ zpowers x ⊓ zpowers y ∧ x * y * x⁻¹ * y⁻¹ ≠ 1 ∧
        zpowers x ≠ zpowers y ∧ zpowers x ⊓ zpowers y ≠ ⊥ ∧
        Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2)) = 2 ∧
        orderOf x = 4 ∧ orderOf y = 4 ∧ orderOf (x * y) = 4) ∧
    (∀ (G : Type u) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ x y : G,
      x * y * x⁻¹ * y⁻¹ ∈ zpowers x ⊓ zpowers y ∧
      (zpowers x ⊓ zpowers y = ⊥ → x * y = y * x)) ∧
    (∀ (G : Type u) [Group G], (∀ H : Subgroup G, H.Normal) →
      (∀ g : G, g ≠ 1 → (orderOf g).Prime) → ∀ x y : G, x * y = y * x) := by
  have gen (G : Type u) [Group G] (h : ∀ H : Subgroup G, H.Normal) (x y : G)
      (b : zpowers x ⊓ zpowers y = ⊥) : x * y = y * x := by
    have := comm_in h x y
    rw [b, mem_bot] at this
    exact commute_of this
  refine ⟨?_, fun G _ h x y => ⟨comm_in h x y, gen G h x y⟩, fun G _ h prime x y => ?_⟩
  · have normal : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
      intro H
      refine ⟨fun n hn g => ?_⟩
      have : ∀ g n : QuaternionGroup 2, g * n * g⁻¹ = n ∨ g * n * g⁻¹ = n⁻¹ := by decide
      rcases this g n with e | e <;> rw [e]
      exacts [hn, inv_mem hn]
    let x : QuaternionGroup 2 := QuaternionGroup.a 1
    let y : QuaternionGroup 2 := QuaternionGroup.xa 0
    have o (z : QuaternionGroup 2) (h4 : z ^ 2 ^ (1 + 1) = 1) (h2 : ¬ z ^ 2 ^ 1 = 1) :
        orderOf z = 4 := orderOf_eq_prime_pow h2 h4
    have ox : orderOf x = 4 := o x (by decide) (by decide)
    have oy : orderOf y = 4 := o y (by decide) (by decide)
    have c := comm_in normal x y
    have c1 : x * y * x⁻¹ * y⁻¹ ≠ 1 := by decide
    have nb : zpowers x ⊓ zpowers y ≠ ⊥ := fun b => c1 (by rw [b, mem_bot] at c; exact c)
    have ne : zpowers x ≠ zpowers y := by
      intro e
      have m : y ∈ zpowers x := e ▸ mem_zpowers y
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
      have : Commute x y := hk ▸ Commute.self_zpow x k
      exact c1 (by rw [this.eq]; group)
    refine ⟨normal, x, y, c, c1, ne, nb, ?_, ox, oy, o _ (by decide) (by decide)⟩
    have d : Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2)) ∣ 4 := by
      have := card_dvd_of_le (inf_le_left : zpowers x ⊓ zpowers y ≤ zpowers x)
      rwa [Nat.card_zpowers, ox] at this
    have n1 : Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2)) ≠ 1 :=
      fun e => nb (eq_bot_of_card_eq _ e)
    have n4 : Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2)) ≠ 4 := by
      intro e
      have a : zpowers x ⊓ zpowers y = zpowers x :=
        eq_of_le_of_card_ge inf_le_left (by rw [Nat.card_zpowers, ox, e])
      have b : zpowers x ⊓ zpowers y = zpowers y :=
        eq_of_le_of_card_ge inf_le_right (by rw [Nat.card_zpowers, oy, e])
      exact ne (a.symm.trans b)
    have le := Nat.le_of_dvd (by norm_num) d
    have pos : 0 < Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2)) := Nat.card_pos
    interval_cases hn : Nat.card (zpowers x ⊓ zpowers y : Subgroup (QuaternionGroup 2))
    · exact (n1 rfl).elim
    · rfl
    · exact absurd d (by norm_num)
    · exact (n4 rfl).elim
  · by_cases hx : x = 1
    · simp [hx]
    have : Fact (orderOf x).Prime := ⟨prime x hx⟩
    have : Finite (zpowers x) := Nat.finite_of_card_ne_zero
      (by rw [Nat.card_zpowers]; exact (prime x hx).ne_zero)
    have d : Nat.card (zpowers x ⊓ zpowers y : Subgroup G) ∣ orderOf x := by
      have := card_dvd_of_le (inf_le_left : zpowers x ⊓ zpowers y ≤ zpowers x)
      rwa [Nat.card_zpowers] at this
    rcases (Nat.dvd_prime (prime x hx)).1 d with e | e
    · exact gen G h x y (eq_bot_of_card_eq _ e)
    · have a : zpowers x ⊓ zpowers y = zpowers x :=
        eq_of_le_of_card_ge inf_le_left (by rw [Nat.card_zpowers, e])
      have m : x ∈ zpowers y := (a ▸ inf_le_right : zpowers x ≤ zpowers y) (mem_zpowers x)
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
      rw [← hk]
      exact (Commute.zpow_self y k).eq

/-! ### 13 -/

/-- `x.tech.ask-for-the-converse.13.solution` -/
theorem orderLines :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (P : Subgroup G).Normal →
      (∀ Q : Sylow p G, (∃ g : G, g • P = Q) ∧ (∀ g : G, g • P = P) ∧ Q = P) ∧
      Nat.card (Sylow p G) = 1) ∧
    (Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧
      (∀ P : Sylow 2 (Perm (Fin 4)), (P : Subgroup (Perm (Fin 4))).index = 3) ∧
      3 % 2 = 1 ∧
      ∃ P Q : Sylow 2 (Perm (Fin 4)),
        Nat.card (P : Subgroup (Perm (Fin 4))) = Nat.card (Q : Subgroup (Perm (Fin 4))) ∧
        (P : Subgroup (Perm (Fin 4))) ≠ Q) := by
  refine ⟨fun G _ _ p _ P hP => ?_, ?_⟩
  · have fix (g : G) : g • P = P := by
      have := hP
      exact Sylow.smul_eq_of_normal
    have all (Q : Sylow p G) : (∃ g : G, g • P = Q) ∧ (∀ g : G, g • P = P) ∧ Q = P := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      exact ⟨⟨g, hg⟩, fix, by rw [← hg, fix]⟩
    exact ⟨all, Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => (all a).2.2.trans (all b).2.2.symm⟩, ⟨P⟩⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have data (P : Sylow 2 (Perm (Fin 4))) : Nat.card (P : Subgroup (Perm (Fin 4))) = 8 ∧
      (P : Subgroup (Perm (Fin 4))).index = 3 := by
    have c : Nat.card (P : Subgroup (Perm (Fin 4))) = 8 := by
      have := P.card_eq_multiplicity
      rw [h24] at this
      have f : (24 : ℕ).factorization 2 = 3 := by
        rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.Prime.factorization_pow Nat.prime_two]
        simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
      rw [f] at this
      exact this
    have := (P : Subgroup (Perm (Fin 4))).card_mul_index
    rw [c, h24] at this
    exact ⟨c, by omega⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Perm (Fin 4))) := inferInstance
  have three : Nat.card (Sylow 2 (Perm (Fin 4))) = 3 := by
    have d := P.card_dvd_index
    rw [(data P).2] at d
    rcases (Nat.dvd_prime Nat.prime_three).1 d with one | h
    swap
    · exact h
    have : Subsingleton (Sylow 2 (Perm (Fin 4))) := (Nat.card_eq_one_iff_unique.1 one).1
    have N : (P : Subgroup (Perm (Fin 4))).Normal := P.normal_of_subsingleton
    have sw : ∀ s : Perm (Fin 4), s.IsSwap → s ∈ (P : Subgroup (Perm (Fin 4))) := by
      intro s hs
      have o : orderOf s = 2 := by
        obtain ⟨a, b, ne, rfl⟩ := hs
        exact orderOf_eq_prime (by rw [sq, swap_mul_self]) (by simpa [swap_eq_one_iff] using ne)
      have pg : IsPGroup 2 (zpowers s) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, o, pow_one])
      obtain ⟨Q, hQ⟩ := pg.exists_le_sylow
      rw [Subsingleton.elim P Q]
      exact hQ (mem_zpowers s)
    have top : (P : Subgroup (Perm (Fin 4))) = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
      exact sw
    have := (data P).1
    rw [top, card_top, h24] at this
    omega
  have : Nontrivial (Sylow 2 (Perm (Fin 4))) := by
    have : Finite (Sylow 2 (Perm (Fin 4))) := inferInstance
    exact Finite.one_lt_card_iff_nontrivial.1 (by rw [three]; norm_num)
  obtain ⟨A, B, ne⟩ := exists_pair_ne (Sylow 2 (Perm (Fin 4)))
  exact ⟨three, fun P => (data P).2, rfl, A, B, by rw [(data A).1, (data B).1],
    fun e => ne (Sylow.ext e)⟩

/-! ### 14 -/

lemma self_normalising {G : Type*} [Group G] [Finite G] (x : G) (m : ℕ) (hm : orderOf x = m)
    (h : ∀ g : G, (∃ k : Fin m, x ^ (k : ℕ) = g * x * g⁻¹) → ∃ k : Fin m, x ^ (k : ℕ) = g)
    (proper : ∃ g : G, ∀ k : Fin m, x ^ (k : ℕ) ≠ g) :
    zpowers x < ⊤ ∧ normalizer (zpowers x : Set G) = zpowers x ∧ ¬ NormalizerCondition G := by
  classical
  have mem (g : G) : g ∈ zpowers x ↔ ∃ k : Fin m, x ^ (k : ℕ) = g := by
    rw [(isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf, Finset.mem_image, hm]
    exact ⟨fun ⟨k, hk, e⟩ => ⟨⟨k, Finset.mem_range.1 hk⟩, e⟩,
      fun ⟨k, e⟩ => ⟨k, Finset.mem_range.2 k.2, e⟩⟩
  have lt : zpowers x < ⊤ := by
    refine lt_top_iff_ne_top.2 fun t => ?_
    obtain ⟨g, hg⟩ := proper
    obtain ⟨k, hk⟩ := (mem g).1 (t ▸ Subgroup.mem_top g)
    exact hg k hk
  have nz : normalizer (zpowers x : Set G) = zpowers x := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    exact (mem g).2 (h g ((mem _).1 ((mem_normalizer_iff.1 hg x).1 (mem_zpowers x))))
  exact ⟨lt, nz, fun c => (c _ lt).ne nz.symm⟩

/-- The three-cycle of `A₄` used in 14. -/
def x3 : alternatingGroup (Fin 4) :=
  ⟨swap 0 1 * swap 1 2, by rw [Perm.mem_alternatingGroup]; decide⟩

/-- `x.tech.ask-for-the-converse.14.solution` -/
theorem normaliserCondition :
    (¬ NormalizerCondition (Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Perm (Fin 3))) ∧
    (¬ NormalizerCondition (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsNilpotent (alternatingGroup (Fin 4))) ∧
    (NormalizerCondition (DihedralGroup 4) ∧ Group.IsNilpotent (DihedralGroup 4)) ∧
    (∀ (G : Type u) [Group G] [Finite G], (∀ H : Subgroup G, H < ⊤ → H < normalizer (H : Set G)) →
      Group.IsNilpotent G ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) ∧
    -- the two named subgroups are proper and equal to their normalisers
    (zpowers (swap (0 : Fin 3) 1) < ⊤ ∧
      normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = zpowers (swap 0 1)) ∧
    (x3 ^ 3 = 1 ∧ x3 ≠ 1 ∧ zpowers x3 < ⊤ ∧
      normalizer (zpowers x3 : Set (alternatingGroup (Fin 4))) = zpowers x3) := by
  have nil (G : Type) [Group G] [Finite G] (n : ¬ NormalizerCondition G) :
      ¬ Group.IsNilpotent G := fun _ => n Group.normalizerCondition_of_isNilpotent
  have n3 := self_normalising (swap (0 : Fin 3) 1) 2 (orderOf_eq_prime (by decide) (by decide))
    (by decide) (by decide)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have n4 := self_normalising x3 3 (orderOf_eq_prime (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have s3 := n3.2.2
  have a4 := n4.2.2
  have d4 : Group.IsNilpotent (DihedralGroup 4) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.of_card (p := 2) (n := 3) (G := DihedralGroup 4)
      (by rw [DihedralGroup.nat_card]; rfl)).isNilpotent
  refine ⟨⟨s3, nil _ s3⟩, ⟨a4, nil _ a4⟩,
    ⟨Group.normalizerCondition_of_isNilpotent, d4⟩, fun G _ _ h => ?_, ⟨n3.1, n3.2.1⟩,
    by decide +kernel, by decide +kernel, n4.1, n4.2.1⟩
  have n : Group.IsNilpotent G := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 2).2 h
  have t : Group.IsNilpotent G ↔
      ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
  exact ⟨n, fun p hp P => t.1 n p hp P⟩

end Arche.Lessons.Sol.L8.B47
