import Mathlib

/-!
Certificates for solutions of exercises on centralisers, the centre and conjugation
(cosets cluster).
-/

namespace Arche.Lessons.Sol.L1.B35

open scoped Pointwise

universe u

/-! ### Centre and centralisers 13 -/

/-- x.grp.cosets.centre-and-centralisers.13.solution -/
theorem centre13 :
    (∀ (G : Type u) [Group G] (x : G),
      let C := Subgroup.centralizer ({x} : Set G);
      (∀ g h : G,
        (g * x * g⁻¹ = h * x * h⁻¹ ↔ (h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = x) ∧
        ((h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = x ↔ h⁻¹ * g ∈ C) ∧
        (h⁻¹ * g ∈ C ↔ (g : G ⧸ C) = (h : G ⧸ C)) ∧
        (g * x * g⁻¹ = h * x * h⁻¹ ↔ (g : G ⧸ C) = (h : G ⧸ C))) ∧
      (∃ f : G ⧸ C → {y : G | IsConj x y},
        (∀ g : G, (f (g : G ⧸ C) : G) = g * x * g⁻¹) ∧ Function.Bijective f) ∧
      Nat.card {y : G | IsConj x y} = C.index) ∧
    ¬ (∀ (G : Type) [Group G] (x : G), (Subgroup.centralizer ({x} : Set G)).Normal) ∧
    ¬ (∀ (G : Type) [Group G] (x g : G),
        g • (Subgroup.centralizer ({x} : Set G) : Set G) =
          MulOpposite.op g • (Subgroup.centralizer ({x} : Set G) : Set G)) := by
  have notn : ¬ (∀ (G : Type) [Group G] (x : G), (Subgroup.centralizer ({x} : Set G)).Normal) := by
    intro h
    have hn := h (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)
    have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈
        Subgroup.centralizer ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) := by
      simp [Subgroup.mem_centralizer_iff]
    have h2 := hn.conj_mem _ h1 (Equiv.swap 0 2)
    rw [Subgroup.mem_centralizer_singleton_iff] at h2
    change _ * _ = _ * _ at h2
    revert h2; decide
  refine ⟨?_, notn, ?_⟩
  · intro G _ x C
    have k1 : ∀ g h : G, (g * x * g⁻¹ = h * x * h⁻¹ ↔ (h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = x) := by
      intro g h
      constructor
      · intro e
        calc (h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = h⁻¹ * (g * x * g⁻¹) * h := by group
          _ = x := by rw [e]; group
      · intro e
        calc g * x * g⁻¹ = h * ((h⁻¹ * g) * x * (h⁻¹ * g)⁻¹) * h⁻¹ := by group
          _ = h * x * h⁻¹ := by rw [e]
    have k2 : ∀ t : G, t * x * t⁻¹ = x ↔ t ∈ C := by
      intro t
      rw [Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
      exact Iff.rfl
    have k3 : ∀ g h : G, h⁻¹ * g ∈ C ↔ (g : G ⧸ C) = (h : G ⧸ C) := by
      intro g h
      rw [eq_comm, QuotientGroup.eq]
    have k4 : ∀ g h : G, g * x * g⁻¹ = h * x * h⁻¹ ↔ (g : G ⧸ C) = (h : G ⧸ C) :=
      fun g h => (k1 g h).trans ((k2 _).trans (k3 g h))
    have hf : ∃ f : G ⧸ C → {y : G | IsConj x y},
        (∀ g : G, (f (g : G ⧸ C) : G) = g * x * g⁻¹) ∧ Function.Bijective f := by
      refine ⟨Quotient.lift (fun g : G => (⟨g * x * g⁻¹, isConj_iff.2 ⟨g, rfl⟩⟩ :
        {y : G | IsConj x y})) (fun a b hab => Subtype.ext ((k4 a b).2 (Quotient.sound hab))),
        fun g => rfl, ?_, ?_⟩
      · intro a b
        induction a using QuotientGroup.induction_on with
        | H a =>
          induction b using QuotientGroup.induction_on with
          | H b => intro e; exact (k4 a b).1 (congrArg Subtype.val e)
      · rintro ⟨y, hy⟩
        obtain ⟨c, hc⟩ := isConj_iff.1 hy
        exact ⟨(c : G ⧸ C), Subtype.ext hc⟩
    refine ⟨fun g h => ⟨k1 g h, k2 _, k3 g h, k4 g h⟩, hf, ?_⟩
    obtain ⟨f, _, hb⟩ := hf
    exact (Nat.card_congr (Equiv.ofBijective f hb)).symm
  · intro h
    apply notn
    intro G _ x
    constructor
    intro n hn g
    have : g * n ∈ g • (Subgroup.centralizer ({x} : Set G) : Set G) :=
      Set.smul_mem_smul_set hn
    rw [h G x g] at this
    obtain ⟨m, hm, e⟩ := this
    have e' : m * g = g * n := e
    rw [← e', mul_inv_cancel_right]
    exact hm

/-! ### Centre and centralisers 14 -/

theorem indexCentreNotPrime (G : Type u) [Group G] : ¬ (Subgroup.center G).index.Prime := by
  intro hp
  have : Fact (Subgroup.center G).index.Prime := ⟨hp⟩
  have hc : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index := rfl
  have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hc
  let _ : CommGroup G := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
    (by rw [QuotientGroup.ker_mk'])
  have : Subgroup.center G = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [Subgroup.mem_center_iff]
    intro b
    exact mul_comm b a
  rw [this, Subgroup.index_top] at hp
  exact Nat.not_prime_one hp

/-- x.grp.cosets.centre-and-centralisers.14.solution -/
theorem centre14 (G : Type u) [Group G] :
    ¬ (Subgroup.center G).index.Prime ∧
    ((Subgroup.center G).index ≠ 0 → (Subgroup.center G).index ≤ 3 →
      (Subgroup.center G).index = 1 ∧ Subgroup.center G = ⊤ ∧ ∀ a b : G, a * b = b * a) := by
  refine ⟨indexCentreNotPrime G, fun h0 h3 => ?_⟩
  have hp := indexCentreNotPrime G
  have h1 : (Subgroup.center G).index = 1 := by
    have h2 : (Subgroup.center G).index ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have h4 : (Subgroup.center G).index ≠ 3 := fun h => hp (h ▸ Nat.prime_three)
    omega
  have ht : Subgroup.center G = ⊤ := Subgroup.index_eq_one.1 h1
  refine ⟨h1, ht, fun a b => ?_⟩
  have : b ∈ Subgroup.center G := by rw [ht]; trivial
  exact Subgroup.mem_center_iff.1 this a

/-! ### Dihedral groups -/

section Dihedral

open DihedralGroup

variable (n : ℕ)

/-- `r^k s`, which Mathlib writes `sr (-k)`. -/
def rs (k : ZMod n) : DihedralGroup n := r k * sr 0

lemma rs_eq (k : ZMod n) : rs n k = sr (-k) := by
  rw [rs, r_mul_sr, zero_sub]

lemma comm_r_r (a b : ZMod n) : Commute (r a : DihedralGroup n) (r b) := by
  rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm]

lemma comm_r_sr (a b : ZMod n) : Commute (r a : DihedralGroup n) (sr b) ↔ 2 * a = 0 := by
  rw [commute_iff_eq, r_mul_sr, sr_mul_r, sr.injEq]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

lemma comm_sr_r (a b : ZMod n) : Commute (sr a : DihedralGroup n) (r b) ↔ 2 * b = 0 := by
  rw [← comm_r_sr n b a]; exact ⟨Commute.symm, Commute.symm⟩

lemma comm_sr_sr (a b : ZMod n) : Commute (sr a : DihedralGroup n) (sr b) ↔ 2 * (b - a) = 0 := by
  rw [commute_iff_eq, sr_mul_sr, sr_mul_sr, r.injEq]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma conj_r_r (j k : ZMod n) : (r j : DihedralGroup n) * r k * (r j)⁻¹ = r k := by
  rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring

lemma conj_sr_r (j k : ZMod n) : (sr j : DihedralGroup n) * r k * (sr j)⁻¹ = r (-k) := by
  rw [inv_sr, sr_mul_r, sr_mul_sr]; congr 1; ring

lemma conj_r_sr (j i : ZMod n) : (r j : DihedralGroup n) * sr i * (r j)⁻¹ = sr (i - 2 * j) := by
  rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring

lemma conj_sr_sr (j i : ZMod n) : (sr j : DihedralGroup n) * sr i * (sr j)⁻¹ = sr (-i + 2 * j) := by
  rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring

lemma isConj_r (k : ZMod n) (y : DihedralGroup n) :
    IsConj (r k) y ↔ y = r k ∨ y = r (-k) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    cases g with
    | r j => left; exact conj_r_r n j k
    | sr j => right; exact conj_sr_r n j k
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, conj_sr_r n 0 k⟩

lemma isConj_sr (i : ZMod n) (y : DihedralGroup n) :
    IsConj (sr i) y ↔ ∃ j : ZMod n, y = sr (i + 2 * j) ∨ y = sr (-i + 2 * j) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    cases g with
    | r j =>
      refine ⟨-j, Or.inl ?_⟩
      rw [conj_r_sr]; congr 1; ring
    | sr j => exact ⟨j, Or.inr (conj_sr_sr n j i)⟩
  · rintro ⟨j, rfl | rfl⟩
    · refine ⟨r (-j), ?_⟩
      rw [conj_r_sr]; congr 1; ring
    · exact ⟨sr j, conj_sr_sr n j i⟩

lemma two_mul_eq_zero_odd (hn : Odd n) (m : ZMod n) : 2 * m = 0 ↔ m = 0 := by
  have h2 : IsUnit (2 : ZMod n) := by
    have : IsUnit ((2 : ℕ) : ZMod n) :=
      (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
    simpa using this
  exact h2.mul_right_eq_zero

lemma two_mul_eq_zero_even [NeZero n] (hn : Even n) (m : ZMod n) :
    2 * m = 0 ↔ m = 0 ∨ m = ((n / 2 : ℕ) : ZMod n) := by
  obtain ⟨t, ht⟩ := hn
  have hn0 : n ≠ 0 := NeZero.ne n
  have htn : n / 2 = t := by omega
  rw [htn]
  have hm : ((m.val : ℕ) : ZMod n) = m := ZMod.natCast_zmod_val m
  have hlt := ZMod.val_lt m
  constructor
  · intro h
    have h' : ((2 * m.val : ℕ) : ZMod n) = 0 := by push_cast; rw [hm]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h'
    obtain ⟨c, hc⟩ := h'
    have hc2 : c < 2 := by
      by_contra hcon
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left n (by omega)
      omega
    interval_cases c
    · left; rw [← hm]; have : m.val = 0 := by omega
      rw [this, Nat.cast_zero]
    · right; rw [← hm]; have : m.val = t := by omega
      rw [this]
  · rintro (rfl | rfl)
    · simp
    · have : ((2 * t : ℕ) : ZMod n) = 0 := by
        rw [two_mul, ← ht, ZMod.natCast_self]
      simpa using this

lemma half_ne_zero (hn : Even n) (h3 : 3 ≤ n) : ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
  obtain ⟨t, ht⟩ := hn
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma cent_r_of_two (k : ZMod n) (hk : 2 * k = 0) :
    Subgroup.centralizer ({r k} : Set (DihedralGroup n)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [Subgroup.mem_centralizer_singleton_iff]
  cases y with
  | r j => exact comm_r_r n j k
  | sr j => exact ((comm_r_sr n k j).2 hk).symm

lemma cent_r_of_not (k : ZMod n) (hk : 2 * k ≠ 0) :
    (Subgroup.centralizer ({r k} : Set (DihedralGroup n)) : Set (DihedralGroup n))
      = Set.range r := by
  ext y
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  cases y with
  | r j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => comm_r_r n j k⟩
  | sr j =>
    constructor
    · intro h
      exact absurd ((comm_r_sr n k j).1 (Commute.symm h)) hk
    · rintro ⟨a, ha⟩; cases ha

lemma cent_sr_odd (hn : Odd n) (i : ZMod n) :
    (Subgroup.centralizer ({sr i} : Set (DihedralGroup n)) : Set (DihedralGroup n))
      = {1, sr i} := by
  ext y
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  change Commute y (sr i) ↔ _
  cases y with
  | r j =>
    rw [comm_r_sr, two_mul_eq_zero_odd n hn]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false]
    rw [one_def, r.injEq]
  | sr j =>
    rw [comm_sr_sr, two_mul_eq_zero_odd n hn, sub_eq_zero,
      show (1 : DihedralGroup n) = r 0 from one_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or, sr.injEq]
    exact eq_comm

lemma cent_sr_even [NeZero n] (hn : Even n) (i : ZMod n) :
    (Subgroup.centralizer ({sr i} : Set (DihedralGroup n)) : Set (DihedralGroup n))
      = {1, r ((n / 2 : ℕ) : ZMod n), sr i, sr (i - ((n / 2 : ℕ) : ZMod n))} := by
  have hh : (2 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = 0 :=
    (two_mul_eq_zero_even n hn _).2 (Or.inr rfl)
  ext y
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  change Commute y (sr i) ↔ _
  cases y with
  | r j =>
    rw [comm_r_sr, two_mul_eq_zero_even n hn]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false]
    rw [one_def, r.injEq, r.injEq]
  | sr j =>
    rw [comm_sr_sr, two_mul_eq_zero_even n hn, sub_eq_zero,
      show (1 : DihedralGroup n) = r 0 from one_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or, sr.injEq]
    constructor
    · rintro (h | h)
      · left; exact h.symm
      · right; rw [← h]; ring
    · rintro (h | h)
      · left; exact h.symm
      · right; rw [h]; ring

lemma card_cent_r [NeZero n] (k : ZMod n) :
    Nat.card (Subgroup.centralizer ({r k} : Set (DihedralGroup n)))
      = if 2 * k = 0 then 2 * n else n := by
  split_ifs with h
  · rw [cent_r_of_two n k h, Subgroup.card_top, DihedralGroup.nat_card]
  · rw [← SetLike.coe_sort_coe, cent_r_of_not n k h, Nat.card_range_of_injective (fun a b e => r.inj e), Nat.card_zmod]

lemma card_cent_sr_odd [NeZero n] (hn : Odd n) (i : ZMod n) :
    Nat.card (Subgroup.centralizer ({sr i} : Set (DihedralGroup n))) = 2 := by
  rw [← SetLike.coe_sort_coe, cent_sr_odd n hn, Nat.card_coe_set_eq, Set.ncard_pair]
  rw [one_def]; exact fun h => by cases h

lemma card_cent_sr_even (hn : Even n) (h3 : 3 ≤ n) (i : ZMod n) :
    Nat.card (Subgroup.centralizer ({sr i} : Set (DihedralGroup n))) = 4 := by
  have : NeZero n := ⟨by omega⟩
  have h0 := half_ne_zero n hn h3
  rw [← SetLike.coe_sort_coe, cent_sr_even n hn, Nat.card_coe_set_eq]
  have h1 : sr i ≠ sr (i - ((n / 2 : ℕ) : ZMod n)) := by
    intro h
    have h' := sr.inj h
    exact h0 (by linear_combination h')
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h1]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, not_false_eq_true]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_def, r.injEq, reduceCtorEq, or_false]
    exact fun h => h0 h.symm

lemma class_card (G : Type*) [Group G] (x : G) :
    Set.ncard {y | IsConj x y} = (Subgroup.centralizer ({x} : Set G)).index := by
  have h1 : {y | IsConj x y} = MulAction.orbit (ConjAct G) x := by
    ext y
    rw [ConjAct.mem_orbit_conjAct, isConj_comm]
    rfl
  rw [h1, ← MulAction.index_stabilizer, ConjAct.stabilizer_eq_centralizer]
  rfl

lemma class_mul_cent (G : Type*) [Group G] (x : G) :
    Set.ncard {y | IsConj x y} * Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G := by
  rw [class_card, mul_comm, Subgroup.card_mul_index]

lemma card_pairs (G : Type*) [Group G] [Fintype G] :
    Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}
      = ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  have e : {p : G × G // p.1 * p.2 = p.2 * p.1} ≃
      Σ x : G, Subgroup.centralizer ({x} : Set G) :=
    { toFun := fun p => ⟨p.1.1, p.1.2,
        Subgroup.mem_centralizer_singleton_iff.2 p.2.symm⟩
      invFun := fun s => ⟨(s.1, s.2.1),
        (Subgroup.mem_centralizer_singleton_iff.1 s.2.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

lemma sum_dihedral [NeZero n] (f : DihedralGroup n → ℕ) :
    ∑ x, f x = ∑ k : ZMod n, f (r k) + ∑ k : ZMod n, f (sr k) := by
  have e : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    { toFun := Sum.elim r sr
      invFun := fun x => match x with
        | .r k => .inl k
        | .sr k => .inr k
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  let e' : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    { toFun := Sum.elim r sr
      invFun := fun x => match x with
        | .r k => .inl k
        | .sr k => .inr k
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [← Equiv.sum_comp e' f, Fintype.sum_sum_type]
  rfl

lemma pairs_count (h3 : 3 ≤ n) :
    Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}
      = if Odd n then n ^ 2 + 3 * n else n ^ 2 + 6 * n := by
  have : NeZero n := ⟨by omega⟩
  rw [card_pairs, sum_dihedral]
  have hr : ∑ k : ZMod n, Nat.card (Subgroup.centralizer ({r k} : Set (DihedralGroup n)))
      = n * n + (Finset.univ.filter (fun k : ZMod n => 2 * k = 0)).card * n := by
    have : ∀ k : ZMod n, Nat.card (Subgroup.centralizer ({r k} : Set (DihedralGroup n)))
        = n + if 2 * k = 0 then n else 0 := by
      intro k; rw [card_cent_r]; split_ifs <;> omega
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hr]
  split_ifs with h
  · have hf : (Finset.univ.filter (fun k : ZMod n => 2 * k = 0)) = {0} := by
      ext k; simp [two_mul_eq_zero_odd n h]
    have hs : ∑ k : ZMod n, Nat.card (Subgroup.centralizer ({sr k} : Set (DihedralGroup n)))
        = n * 2 := by
      simp only [card_cent_sr_odd n h, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [hf, hs, Finset.card_singleton]; ring
  · have he : Even n := Nat.not_odd_iff_even.1 h
    have hf : (Finset.univ.filter (fun k : ZMod n => 2 * k = 0))
        = {0, ((n / 2 : ℕ) : ZMod n)} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, two_mul_eq_zero_even n he]
    have hs : ∑ k : ZMod n, Nat.card (Subgroup.centralizer ({sr k} : Set (DihedralGroup n)))
        = n * 4 := by
      simp only [card_cent_sr_even n he h3, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul]
    rw [hf, hs, Finset.card_pair (half_ne_zero n he h3).symm]; ring

lemma classes_count (h3 : 3 ≤ n) :
    Nat.card (ConjClasses (DihedralGroup n)) = if Odd n then (n + 3) / 2 else (n + 6) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 := card_comm_eq_card_conjClasses_mul_card (DihedralGroup n)
  have h2 : Nat.card {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2}
      = if Odd n then n ^ 2 + 3 * n else n ^ 2 + 6 * n := pairs_count n h3
  rw [h2, DihedralGroup.nat_card] at h1
  have key : ∀ c m : ℕ, n ^ 2 + m * n = c * (2 * n) → 2 * c = n + m := by
    intro c m h
    have : (2 * c) * n = (n + m) * n := by
      calc (2 * c) * n = c * (2 * n) := by ring
        _ = (n + m) * n := by rw [← h]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  split_ifs at h1 ⊢ <;> · have := key _ _ h1; omega

lemma parity_iff [NeZero n] (hn : Even n) (i m : ZMod n) :
    (∃ j : ZMod n, m = i + 2 * j ∨ m = -i + 2 * j) ↔
      ZMod.castHom hn.two_dvd (ZMod 2) m = ZMod.castHom hn.two_dvd (ZMod 2) i := by
  have neg2 : ∀ a : ZMod 2, -a = a := by decide
  have two0 : (2 : ZMod 2) = 0 := by decide
  constructor
  · rintro ⟨j, rfl | rfl⟩ <;> simp only [map_add, map_mul, map_neg, map_ofNat, two0, zero_mul,
      add_zero, neg2]
  · intro h
    have h0 : ZMod.castHom hn.two_dvd (ZMod 2) (m - i) = 0 := by rw [map_sub, h, sub_self]
    have hv : ((m - i).val : ZMod n) = m - i := ZMod.natCast_zmod_val _
    rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨c, hc⟩ := h0
    refine ⟨(c : ZMod n), Or.inl ?_⟩
    rw [hc] at hv; push_cast at hv
    linear_combination -hv

lemma class_sr_odd (hn : Odd n) (i : ZMod n) :
    {y : DihedralGroup n | IsConj (sr i) y} = Set.range sr := by
  have h2 : IsUnit (2 : ZMod n) := by
    have : IsUnit ((2 : ℕ) : ZMod n) :=
      (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
    simpa using this
  obtain ⟨u, hu⟩ := h2.exists_right_inv
  ext y
  rw [Set.mem_setOf_eq, isConj_sr]
  constructor
  · rintro ⟨j, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨u * (m - i), Or.inl ?_⟩
    congr 1
    linear_combination -(m - i) * hu

lemma class_sr_even [NeZero n] (hn : Even n) (i : ZMod n) :
    {y : DihedralGroup n | IsConj (sr i) y}
      = sr '' {m | ZMod.castHom hn.two_dvd (ZMod 2) m = ZMod.castHom hn.two_dvd (ZMod 2) i} := by
  ext y
  rw [Set.mem_setOf_eq, isConj_sr]
  constructor
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨_, (parity_iff n hn i _).1 ⟨j, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, (parity_iff n hn i _).1 ⟨j, Or.inr rfl⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨j, h | h⟩ := (parity_iff n hn i m).2 hm
    · exact ⟨j, Or.inl (by rw [h])⟩
    · exact ⟨j, Or.inr (by rw [h])⟩

end Dihedral

section Dihedral16

open DihedralGroup

/-- x.grp.cosets.centre-and-centralisers.16.solution -/
theorem centre16 (n : ℕ) (h3 : 3 ≤ n) :
    -- (a) rotations
    (∀ k : ZMod n, (∀ j : ZMod n, Commute (r k : DihedralGroup n) (r j)) ∧
      (∀ j : ZMod n, Commute (r k : DihedralGroup n) (rs n j) ↔ 2 * k = 0) ∧
      (2 * k = 0 → Subgroup.centralizer ({r k} : Set (DihedralGroup n)) = ⊤) ∧
      (2 * k ≠ 0 → (Subgroup.centralizer ({r k} : Set (DihedralGroup n)) : Set (DihedralGroup n))
        = Set.range r)) ∧
    (∀ k : ZMod n, 2 * k = 0 ↔ k = 0 ∨ (Even n ∧ k = ((n / 2 : ℕ) : ZMod n))) ∧
    -- (a) reflections
    (∀ k j : ZMod n, (Commute (rs n k) (r j) ↔ 2 * j = 0) ∧
      (Commute (rs n k) (rs n j) ↔ 2 * (k - j) = 0)) ∧
    (Odd n → ∀ k : ZMod n,
      (Subgroup.centralizer ({rs n k} : Set (DihedralGroup n)) : Set (DihedralGroup n))
        = {1, rs n k}) ∧
    (Even n → ∀ k : ZMod n,
      (Subgroup.centralizer ({rs n k} : Set (DihedralGroup n)) : Set (DihedralGroup n))
        = {1, r ((n / 2 : ℕ) : ZMod n), rs n k, rs n (k + ((n / 2 : ℕ) : ZMod n))}) ∧
    -- (b) class sizes
    (∀ k : ZMod n, 2 * k = 0 → Set.ncard {y : DihedralGroup n | IsConj (r k) y} = 1) ∧
    (∀ k : ZMod n, 2 * k ≠ 0 →
      {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)} ∧
      Set.ncard {y : DihedralGroup n | IsConj (r k) y} = 2) ∧
    (∀ k : ZMod n, Set.ncard {y : DihedralGroup n | IsConj (rs n k) y}
      = if Odd n then n else n / 2) ∧
    -- (c) numbers of classes
    (Nat.card (ConjClasses (DihedralGroup 3)) = 3 ∧ Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
      Nat.card (ConjClasses (DihedralGroup 5)) = 4 ∧ Nat.card (ConjClasses (DihedralGroup 6)) = 6) ∧
    Nat.card (ConjClasses (DihedralGroup n)) = (if Odd n then (n + 3) / 2 else (n + 6) / 2) ∧
    (∀ j k : ZMod n,
      (r j : DihedralGroup n) * rs n k * (r j)⁻¹ = rs n (k + 2 * j) ∧
      rs n j * rs n k * (rs n j)⁻¹ = rs n (2 * j - k)) ∧
    (∀ (g : DihedralGroup n) (k : ZMod n),
      (∃ m, g * r k * g⁻¹ = r m) ∧ (∃ m, g * rs n k * g⁻¹ = rs n m)) ∧
    -- (d) commuting pairs
    Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}
      = (if Odd n then n ^ 2 + 3 * n else n ^ 2 + 6 * n) ∧
    Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}
      = Nat.card (DihedralGroup n) * Nat.card (ConjClasses (DihedralGroup n)) ∧
    -- the proportion of commuting pairs
    ((Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup n) : ℚ) ^ 2
      = if Odd n then ((n : ℚ) + 3) / (4 * n) else ((n : ℚ) + 6) / (4 * n)) ∧
    ((Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup n) : ℚ) ^ 2 ≤ 5 / 8) ∧
    ((Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup n) : ℚ) ^ 2 = 5 / 8 ↔ n = 4) ∧
    Filter.Tendsto (fun m : ℕ =>
      (Nat.card {p : DihedralGroup m × DihedralGroup m // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup m) : ℚ) ^ 2) Filter.atTop (nhds (1 / 4)) := by
  have : NeZero n := ⟨by omega⟩
  have prop : ∀ m : ℕ, 3 ≤ m →
      (Nat.card {p : DihedralGroup m × DihedralGroup m // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup m) : ℚ) ^ 2
      = if Odd m then ((m : ℚ) + 3) / (4 * m) else ((m : ℚ) + 6) / (4 * m) := by
    intro m hm
    have : (m : ℚ) ≠ 0 := by
      have : m ≠ 0 := by omega
      exact_mod_cast this
    rw [pairs_count m hm, DihedralGroup.nat_card]
    split_ifs <;> · push_cast; field_simp; ring
  have rs2 : ∀ a b : ZMod n, (-a : ZMod n) = -b ↔ a = b := fun a b => neg_inj
  have bound : (Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup n) : ℚ) ^ 2 ≤ 5 / 8 ∧
      ((Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1} : ℚ)
        / (Nat.card (DihedralGroup n) : ℚ) ^ 2 = 5 / 8 ↔ n = 4) := by
    have hpos : (0 : ℚ) < 4 * n := by
      have : (0 : ℚ) < n := by
        have : 0 < n := by omega
        exact_mod_cast this
      linarith
    rw [prop n h3]
    split_ifs with h
    · have h3' : (3 : ℚ) ≤ n := by exact_mod_cast h3
      have hlt : ((n : ℚ) + 3) / (4 * n) < 5 / 8 := by
        rw [div_lt_iff₀ hpos]; linarith
      refine ⟨hlt.le, fun e => absurd e hlt.ne, ?_⟩
      rintro rfl
      exact absurd h (by decide)
    · have he : Even n := Nat.not_odd_iff_even.1 h
      have h4 : 4 ≤ n := by obtain ⟨t, ht⟩ := he; omega
      have h4' : (4 : ℚ) ≤ n := by exact_mod_cast h4
      refine ⟨by rw [div_le_iff₀ hpos]; linarith, ?_⟩
      rw [div_eq_iff hpos.ne']
      constructor
      · intro e
        have : (n : ℚ) = 4 := by linarith
        exact_mod_cast this
      · rintro rfl; norm_num
  have counts : ∀ m : ℕ, 3 ≤ m → Nat.card (ConjClasses (DihedralGroup m))
      = if Odd m then (m + 3) / 2 else (m + 6) / 2 := classes_count
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, counts n h3, ?_, ?_, pairs_count n h3, ?_,
    prop n h3, bound.1, bound.2, ?_⟩
  · intro k
    refine ⟨comm_r_r n k, fun j => ?_, cent_r_of_two n k, cent_r_of_not n k⟩
    rw [rs_eq, comm_r_sr]
  · intro k
    rcases Nat.even_or_odd n with h | h
    · rw [two_mul_eq_zero_even n h]; simp [h]
    · rw [two_mul_eq_zero_odd n h]; simp [Nat.not_even_iff_odd.2 h]
  · intro k j
    refine ⟨by rw [rs_eq, comm_sr_r], ?_⟩
    rw [rs_eq, rs_eq, comm_sr_sr]
    rw [show -j - -k = k - j by ring]
  · intro h k
    rw [rs_eq, cent_sr_odd n h]
  · intro h k
    have hh : (2 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = 0 :=
      (two_mul_eq_zero_even n h _).2 (Or.inr rfl)
    simp only [rs_eq]
    rw [cent_sr_even n h]
    rw [show -(k + ((n / 2 : ℕ) : ZMod n)) = -k - ((n / 2 : ℕ) : ZMod n) by ring]
  · intro k hk
    have : {y : DihedralGroup n | IsConj (r k) y} = {r k} := by
      ext y
      have e : -k = k := by linear_combination -hk
      change IsConj (r k) y ↔ y = r k
      rw [isConj_r, e, or_self]
    rw [this, Set.ncard_singleton]
  · intro k hk
    have : {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)} := by
      ext y; exact isConj_r n k y
    refine ⟨this, ?_⟩
    rw [this, Set.ncard_pair]
    intro h
    have h' := r.inj h
    exact hk (by linear_combination h')
  · intro k
    have key := class_mul_cent (DihedralGroup n) (rs n k)
    rw [rs_eq] at key ⊢
    rw [DihedralGroup.nat_card] at key
    split_ifs with h
    · rw [card_cent_sr_odd n h] at key; omega
    · rw [card_cent_sr_even n (Nat.not_odd_iff_even.1 h) h3] at key; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [counts 3 (by norm_num), if_pos (by decide)]
    · rw [counts 4 (by norm_num), if_neg (by decide)]
    · rw [counts 5 (by norm_num), if_pos (by decide)]
    · rw [counts 6 (by norm_num), if_neg (by decide)]
  · intro j k
    refine ⟨?_, ?_⟩
    · rw [rs_eq, rs_eq, conj_r_sr]; congr 1; ring
    · rw [rs_eq, rs_eq, rs_eq, conj_sr_sr]; congr 1; ring
  · intro g k
    cases g with
    | r j =>
      refine ⟨⟨k, conj_r_r n j k⟩, k + 2 * j, ?_⟩
      rw [rs_eq, rs_eq, conj_r_sr]; congr 1; ring
    | sr j =>
      refine ⟨⟨-k, conj_sr_r n j k⟩, -2 * j - k, ?_⟩
      rw [rs_eq, rs_eq, conj_sr_sr]; congr 1; ring
  · have h1 := card_comm_eq_card_conjClasses_mul_card (DihedralGroup n)
    rw [mul_comm]
    exact h1
  · have lim : ∀ c : ℚ, Filter.Tendsto (fun m : ℕ => ((m : ℚ) + c) / (4 * m)) Filter.atTop
        (nhds (1 / 4)) := by
      intro c
      have h1 : Filter.Tendsto (fun m : ℕ => 1 / 4 + c / 4 * (1 / (m : ℚ))) Filter.atTop
          (nhds (1 / 4 + c / 4 * 0)) :=
        (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_add _
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with m hm
      have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    have h3l := lim 3
    have h6l := lim 6
    rw [Metric.tendsto_atTop] at h3l h6l ⊢
    intro ε hε
    obtain ⟨N1, h1⟩ := h3l ε hε
    obtain ⟨N2, h2⟩ := h6l ε hε
    refine ⟨max 3 (max N1 N2), fun m hm => ?_⟩
    rw [prop m (le_trans (le_max_left _ _) hm)]
    split_ifs
    · exact h1 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    · exact h2 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)

/-! ### Conjugation 02 -/

/-- x.grp.cosets.conjugation.02.solution -/
theorem conjugation02 :
    -- D_5
    (∀ x y : DihedralGroup 5, IsConj x y ↔
      ∃ S ∈ ([{1}, {r 1, r 4}, {r 2, r 3},
        {rs 5 0, rs 5 1, rs 5 2, rs 5 3, rs 5 4}] : List (Finset (DihedralGroup 5))),
        x ∈ S ∧ y ∈ S) ∧
    ([{1}, {r 1, r 4}, {r 2, r 3}, {rs 5 0, rs 5 1, rs 5 2, rs 5 3, rs 5 4}] :
      List (Finset (DihedralGroup 5))).map Finset.card = [1, 2, 2, 5] ∧
    Nat.card (ConjClasses (DihedralGroup 5)) = 4 ∧
    -- D_6
    (∀ x y : DihedralGroup 6, IsConj x y ↔
      ∃ S ∈ ([{1}, {r 3}, {r 1, r 5}, {r 2, r 4}, {rs 6 0, rs 6 2, rs 6 4},
        {rs 6 1, rs 6 3, rs 6 5}] : List (Finset (DihedralGroup 6))), x ∈ S ∧ y ∈ S) ∧
    ([{1}, {r 3}, {r 1, r 5}, {r 2, r 4}, {rs 6 0, rs 6 2, rs 6 4}, {rs 6 1, rs 6 3, rs 6 5}] :
      List (Finset (DihedralGroup 6))).map Finset.card = [1, 1, 2, 2, 3, 3] ∧
    Nat.card (ConjClasses (DihedralGroup 6)) = 6 ∧
    -- general n
    (∀ n : ℕ, 3 ≤ n →
      (∀ (k : ZMod n) (y : DihedralGroup n), IsConj (r k) y ↔ y = r k ∨ y = r (-k)) ∧
      (∀ k : ZMod n, (r k : DihedralGroup n) = r (-k) ↔
        k = 0 ∨ (Even n ∧ k = ((n / 2 : ℕ) : ZMod n))) ∧
      (∀ (k : ZMod n) (y : DihedralGroup n), IsConj (rs n k) y ↔
        ∃ j : ZMod n, y = rs n (k + 2 * j) ∨ y = rs n (-k + 2 * j)) ∧
      (Odd n → ∀ k : ZMod n, {y : DihedralGroup n | IsConj (rs n k) y} = Set.range (rs n)) ∧
      (∀ h : Even n, ∀ k : ZMod n, {y : DihedralGroup n | IsConj (rs n k) y}
          = rs n '' {m | ZMod.castHom h.two_dvd (ZMod 2) m = ZMod.castHom h.two_dvd (ZMod 2) k} ∧
        Set.ncard {y : DihedralGroup n | IsConj (rs n k) y} = n / 2) ∧
      Nat.card (ConjClasses (DihedralGroup n)) = if Odd n then (n + 3) / 2 else (n + 6) / 2) := by
  refine ⟨?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · simp only [isConj_iff, rs]; decide
  · rw [classes_count 5 (by norm_num), if_pos (by decide)]
  · simp only [isConj_iff, rs]; decide
  · rw [classes_count 6 (by norm_num), if_neg (by decide)]
  intro n h3
  have : NeZero n := ⟨by omega⟩
  have neg2 : ∀ a : ZMod 2, -a = a := by decide
  refine ⟨isConj_r n, ?_, ?_, ?_, ?_, classes_count n h3⟩
  · intro k
    rw [r.injEq]
    have : k = -k ↔ 2 * k = 0 := by
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    rw [this]
    rcases Nat.even_or_odd n with h | h
    · rw [two_mul_eq_zero_even n h]; simp [h]
    · rw [two_mul_eq_zero_odd n h]; simp [Nat.not_even_iff_odd.2 h]
  · intro k y
    simp only [rs_eq]
    rw [isConj_sr]
    constructor
    · rintro ⟨j, h | h⟩
      · refine ⟨-j, Or.inl ?_⟩
        rw [h]; congr 1; ring
      · refine ⟨-j, Or.inr ?_⟩
        rw [h]; congr 1; ring
    · rintro ⟨j, h | h⟩
      · refine ⟨-j, Or.inl ?_⟩
        rw [h]; congr 1; ring
      · refine ⟨-j, Or.inr ?_⟩
        rw [h]; congr 1; ring
  · intro h k
    rw [rs_eq, class_sr_odd n h]
    ext y
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨-m, by rw [rs_eq, neg_neg]⟩
    · rintro ⟨m, rfl⟩; exact ⟨-m, by rw [rs_eq]⟩
  · intro h k
    refine ⟨?_, ?_⟩
    · rw [rs_eq, class_sr_even n h]
      ext y
      constructor
      · rintro ⟨m, hm, rfl⟩
        refine ⟨-m, ?_, by rw [rs_eq, neg_neg]⟩
        simp only [Set.mem_setOf_eq, map_neg, neg2] at hm ⊢
        exact hm
      · rintro ⟨m, hm, rfl⟩
        refine ⟨-m, ?_, by rw [rs_eq]⟩
        simp only [Set.mem_setOf_eq, map_neg, neg2] at hm ⊢
        exact hm
    · have key := class_mul_cent (DihedralGroup n) (rs n k)
      rw [rs_eq] at key ⊢
      rw [DihedralGroup.nat_card, card_cent_sr_even n h h3] at key
      omega

end Dihedral16

/-! ### Centre and centralisers 17 -/

/-- x.grp.cosets.centre-and-centralisers.17.solution -/
theorem centre17 :
    (∀ (G : Type u) [Group G] [Fintype G],
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}
          = ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) ∧
      (∀ x : G, Set.ncard {y | IsConj x y} * Nat.card (Subgroup.centralizer ({x} : Set G))
          = Nat.card G) ∧
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Nat.card (ConjClasses G) * Nat.card G) ∧
    (Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 ∧
      Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18) ∧
    (Nat.card (ConjClasses (alternatingGroup (Fin 4))) = 4 ∧
      Nat.card {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) // p.1 * p.2 = p.2 * p.1}
        = 48) ∧
    (Nat.card (ConjClasses (Equiv.Perm (Fin 4))) = 5 ∧
      Nat.card {p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) // p.1 * p.2 = p.2 * p.1} = 120) ∧
    (let reps : List (Equiv.Perm (Fin 4)) :=
        [1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, c[0, 1, 2], c[0, 1, 2, 3]];
      (∀ x : Equiv.Perm (Fin 4), ∃ y ∈ reps, IsConj y x) ∧
      reps.Pairwise (fun a b => ¬ IsConj a b)) := by
  have gen : ∀ (G : Type u) [Group G] [Fintype G],
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Nat.card (ConjClasses G) * Nat.card G :=
    fun G _ _ => card_comm_eq_card_conjClasses_mul_card G
  have h3 : Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1}
      = 18 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hA : Nat.card {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
      p.1 * p.2 = p.2 * p.1} = 48 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have h4 : Nat.card {p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) // p.1 * p.2 = p.2 * p.1}
      = 120 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨fun G _ _ => ⟨card_pairs G, class_mul_cent G,
      card_comm_eq_card_conjClasses_mul_card G⟩, ⟨?_, h3⟩, ⟨?_, hA⟩, ⟨?_, h4⟩, ?_⟩
  · have e : Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1}
        = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) * Nat.card (Equiv.Perm (Fin 3)) :=
      card_comm_eq_card_conjClasses_mul_card _
    have c : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h3, c] at e; omega
  · have e : Nat.card {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
          p.1 * p.2 = p.2 * p.1}
        = Nat.card (ConjClasses (alternatingGroup (Fin 4))) * Nat.card (alternatingGroup (Fin 4)) :=
      card_comm_eq_card_conjClasses_mul_card _
    have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hA, c] at e; omega
  · have e : Nat.card {p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) // p.1 * p.2 = p.2 * p.1}
        = Nat.card (ConjClasses (Equiv.Perm (Fin 4))) * Nat.card (Equiv.Perm (Fin 4)) :=
      card_comm_eq_card_conjClasses_mul_card _
    have c : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h4, c] at e; omega
  · intro reps
    simp only [reps, isConj_iff]
    constructor
    · decide +kernel
    · decide +kernel

/-! ### Centre and centralisers 18 -/

theorem pCentre (G : Type u) [Group G] (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (hG : Nat.card G = p ^ n) :
    (∀ x : G, Set.ncard {y | IsConj x y} = (Subgroup.centralizer ({x} : Set G)).index ∧
      (Set.ncard {y | IsConj x y} = 1 ∨ p ∣ Set.ncard {y | IsConj x y}) ∧
      (Set.ncard {y | IsConj x y} = 1 ↔ x ∈ Subgroup.center G)) ∧
    p ∣ Nat.card (Subgroup.center G) ∧ p ≤ Nat.card (Subgroup.center G) ∧
    Subgroup.center G ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have hpG : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hG]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have hZ : Nontrivial (Subgroup.center G) := hpG.center_nontrivial
  have hZp : p ∣ Nat.card (Subgroup.center G) := by
    have hz : IsPGroup p (Subgroup.center G) := hpG.to_subgroup _
    obtain ⟨k, hk, e⟩ := hz.nontrivial_iff_card.1 hZ
    rw [e]; exact dvd_pow_self p hk.ne'
  refine ⟨fun x => ?_, hZp, Nat.le_of_dvd Nat.card_pos hZp, ?_⟩
  · have h1 := class_card G x
    refine ⟨h1, ?_, ?_⟩
    · have h2 : (Subgroup.centralizer ({x} : Set G)).index ∣ p ^ n :=
        hG ▸ Subgroup.index_dvd_card _
      obtain ⟨k, _, e⟩ := (Nat.dvd_prime_pow hp).1 h2
      rw [h1, e]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · left; simp
      · right; exact dvd_pow_self p hk.ne'
    · rw [h1, Subgroup.index_eq_one, eq_top_iff, Subgroup.mem_center_iff]
      constructor
      · intro h g
        exact Subgroup.mem_centralizer_singleton_iff.1 (h (Subgroup.mem_top g))
      · intro h g _
        exact Subgroup.mem_centralizer_singleton_iff.2 (h g)
  · exact (Subgroup.nontrivial_iff_ne_bot _).1 hZ

/-- x.grp.cosets.centre-and-centralisers.18.solution -/
theorem centre18 (G : Type u) [Group G] (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (hG : Nat.card G = p ^ n) :
    (∀ x : G, (Set.ncard {y | IsConj x y} = 1 ∨ p ∣ Set.ncard {y | IsConj x y}) ∧
      (Set.ncard {y | IsConj x y} = 1 ↔ x ∈ Subgroup.center G)) ∧
    p ∣ Nat.card (Subgroup.center G) ∧ p ≤ Nat.card (Subgroup.center G) ∧
    Subgroup.center G ≠ ⊥ := by
  obtain ⟨h1, h2⟩ := pCentre G p n hp hn hG
  exact ⟨fun x => (h1 x).2, h2⟩

/-! ### Centre and centralisers 19 -/

/-- x.grp.cosets.centre-and-centralisers.19.solution -/
theorem centre19 :
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (a b : Fin n),
      σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b)) ∧
    (∀ (n : ℕ), ∀ σ ∈ Subgroup.center (Equiv.Perm (Fin n)), ∀ a b : Fin n, a ≠ b →
      ({σ a, σ b} : Set (Fin n)) = {a, b}) ∧
    (∀ n : ℕ, 3 ≤ n → Subgroup.center (Equiv.Perm (Fin n)) = ⊥) ∧
    (Nat.card (Equiv.Perm (Fin 1)) = 1 ∧ Subgroup.center (Equiv.Perm (Fin 1)) = ⊤ ∧
      (∀ a b : Equiv.Perm (Fin 1), a * b = b * a)) ∧
    (Nat.card (Equiv.Perm (Fin 2)) = 2 ∧ Subgroup.center (Equiv.Perm (Fin 2)) = ⊤ ∧
      (∀ a b : Equiv.Perm (Fin 2), a * b = b * a)) := by
  have conj : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (a b : Fin n),
      σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
    intro n σ a b
    rw [Equiv.swap_apply_apply]
  have carry : ∀ (n : ℕ), ∀ σ ∈ Subgroup.center (Equiv.Perm (Fin n)), ∀ a b : Fin n, a ≠ b →
      ({σ a, σ b} : Set (Fin n)) = {a, b} := by
    intro n σ hσ a b hab
    have e : Equiv.swap (σ a) (σ b) = Equiv.swap a b := by
      rw [← conj, ← Subgroup.mem_center_iff.1 hσ (Equiv.swap a b), mul_inv_cancel_right]
    have hs : ∀ x y : Fin n, x ≠ y → {z | Equiv.swap x y z ≠ z} = ({x, y} : Set (Fin n)) := by
      intro x y hxy
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Equiv.swap_apply_ne_self_iff]
      exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩
    rw [← hs _ _ (σ.injective.ne hab), ← hs a b hab, e]
  refine ⟨conj, carry, ?_, ?_, ?_⟩
  · intro n hn
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    refine Equiv.ext fun a => ?_
    have : 1 < (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.1 this
    have hba : b ≠ a := (Finset.mem_erase.1 hb).1
    have hca : c ≠ a := (Finset.mem_erase.1 hc).1
    have m1 : σ a ∈ ({a, b} : Set (Fin n)) := by
      rw [← carry n σ hσ a b hba.symm]; exact Set.mem_insert _ _
    have m2 : σ a ∈ ({a, c} : Set (Fin n)) := by
      rw [← carry n σ hσ a c hca.symm]; exact Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2
    rcases m1 with h | h
    · exact h
    · rcases m2 with h' | h'
      · exact h'
      · exact absurd (h.symm.trans h') hbc
  · have c : ∀ a b : Equiv.Perm (Fin 1), a * b = b * a := by decide
    refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_, c⟩
    rw [eq_top_iff]
    intro x _
    exact Subgroup.mem_center_iff.2 (fun g => c g x)
  · have c : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide
    refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_, c⟩
    rw [eq_top_iff]
    intro x _
    exact Subgroup.mem_center_iff.2 (fun g => c g x)

/-! ### Centre and centralisers 22 -/

theorem cubeGroup (G : Type u) [Group G] (p : ℕ) (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) = p ∧
    (∀ x : G, x ∉ Subgroup.center G →
      Nat.card (Subgroup.centralizer ({x} : Set G)) = p ^ 2 ∧ Set.ncard {y | IsConj x y} = p) ∧
    (∀ x : G, x ∈ Subgroup.center G → Set.ncard {y | IsConj x y} = 1) ∧
    Nat.card (ConjClasses G) = p ^ 2 + p - 1 ∧
    (Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} : ℚ) / (Nat.card G : ℚ) ^ 2
      = ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have h18 := pCentre G p 3 hp (by norm_num) hG
  have hZne : Subgroup.center G ≠ ⊤ := by
    intro h
    apply hna
    intro a b
    have : b ∈ Subgroup.center G := by rw [h]; trivial
    exact Subgroup.mem_center_iff.1 this a
  have hZdvd : Nat.card (Subgroup.center G) ∣ p ^ 3 := hG ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow hp).1 hZdvd
  have hidx : Nat.card (Subgroup.center G) * (Subgroup.center G).index = p ^ 3 :=
    hG ▸ Subgroup.card_mul_index _
  have hk1 : k = 1 := by
    have h0 : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at hk
      have := h18.2.2.1
      have := hp.one_lt
      omega
    have h3 : k ≠ 3 := by
      intro h
      rw [h] at hk
      exact hZne (Subgroup.eq_top_of_card_eq _ (by rw [hk, hG]))
    have h2 : k ≠ 2 := by
      intro h
      rw [h] at hk
      rw [hk] at hidx
      have : (Subgroup.center G).index = p := by
        have e : p ^ 2 * (Subgroup.center G).index = p ^ 2 * p := by rw [hidx]; ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) e
      exact indexCentreNotPrime G (this ▸ hp)
    omega
  have hZ : Nat.card (Subgroup.center G) = p := by rw [hk, hk1, pow_one]
  have hC : ∀ x : G, x ∉ Subgroup.center G →
      Nat.card (Subgroup.centralizer ({x} : Set G)) = p ^ 2 ∧ Set.ncard {y | IsConj x y} = p := by
    intro x hx
    have hsub : Subgroup.center G < Subgroup.centralizer ({x} : Set G) := by
      refine lt_of_le_of_ne (Subgroup.center_le_centralizer _) (fun h => hx ?_)
      rw [h]
      exact Subgroup.mem_centralizer_singleton_iff.2 rfl
    have htop : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
      intro h
      apply hx
      rw [Subgroup.mem_center_iff]
      intro g
      have : g ∈ Subgroup.centralizer ({x} : Set G) := by rw [h]; trivial
      exact Subgroup.mem_centralizer_singleton_iff.1 this
    have hdvd : Nat.card (Subgroup.centralizer ({x} : Set G)) ∣ p ^ 3 :=
      hG ▸ Subgroup.card_subgroup_dvd_card _
    obtain ⟨m, hm3, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hm1 : m ≠ 1 := by
      intro h
      rw [h, pow_one] at hm
      exact hsub.ne (Subgroup.eq_of_le_of_card_ge hsub.le (by rw [hZ, hm]))
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, pow_zero] at hm
      have := Subgroup.card_le_of_le hsub.le
      have := hp.one_lt
      omega
    have hm3' : m ≠ 3 := by
      intro h
      rw [h] at hm
      exact htop (Subgroup.eq_top_of_card_eq _ (by rw [hm, hG]))
    have hm2 : m = 2 := by omega
    rw [hm2] at hm
    refine ⟨hm, ?_⟩
    have key := class_mul_cent G x
    rw [hm, hG] at key
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [key]; ring)
  have h1 : ∀ x : G, x ∈ Subgroup.center G → Set.ncard {y | IsConj x y} = 1 :=
    fun x hx => ((h18.1 x).2.2).2 hx
  have hpairs : Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} = (p ^ 2 + p - 1) * p ^ 3 := by
    classical
    have := Fintype.ofFinite G
    rw [card_pairs]
    have hc : ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G))
        = if x ∈ Subgroup.center G then p ^ 3 else p ^ 2 := by
      intro x
      split_ifs with h
      · have : Subgroup.centralizer ({x} : Set G) = ⊤ := by
          rw [eq_top_iff]
          intro g _
          exact Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_center_iff.1 h g)
        rw [this, Subgroup.card_top, hG]
      · exact (hC x h).1
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have e1 : (Finset.univ.filter (fun x : G => x ∈ Subgroup.center G)).card = p := by
      rw [← hZ, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e2 : (Finset.univ.filter (fun x : G => x ∉ Subgroup.center G)).card = p ^ 3 - p := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : G => x ∈ Subgroup.center G)
      rw [e1, Finset.card_univ, ← Nat.card_eq_fintype_card, hG] at this
      omega
    rw [e1, e2]
    have a1 : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
    have a2 : 1 ≤ p ^ 2 + p := by have := hp.pos; omega
    zify [a1, a2]
    ring
  have hk' : Nat.card (ConjClasses G) = p ^ 2 + p - 1 := by
    have e : Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1}
        = Nat.card (ConjClasses G) * Nat.card G := card_comm_eq_card_conjClasses_mul_card G
    rw [hpairs, hG] at e
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) e).symm
  refine ⟨hZ, hC, h1, hk', ?_⟩
  have a2 : 1 ≤ p ^ 2 + p := by have := hp.pos; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hpairs, hG]
  push_cast [Nat.cast_sub a2]
  field_simp

/-- The group `UT_3(Z/3)`, with `⟨a, b, c⟩` standing for the matrix `M(a, b, c)`. -/
@[ext] structure H3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq, Fintype

instance : Mul H3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩⟩
instance : One H3 := ⟨⟨0, 0, 0⟩⟩
instance : Inv H3 := ⟨fun x => ⟨-x.a, x.a * x.c - x.b, -x.c⟩⟩
instance : Group H3 :=
  Group.ofLeftAxioms
    (fun x y z => H3.ext (add_assoc _ _ _)
      (show x.b + y.b + x.a * y.c + z.b + (x.a + y.a) * z.c
          = x.b + (y.b + z.b + y.a * z.c) + x.a * (y.c + z.c) by ring)
      (add_assoc _ _ _))
    (fun x => H3.ext (zero_add _) (show (0 : ZMod 3) + x.b + 0 * x.c = x.b by ring) (zero_add _))
    (fun x => H3.ext (neg_add_cancel _)
      (show x.a * x.c - x.b + x.b + -x.a * x.c = 0 by ring) (neg_add_cancel _))

def H3.mat (x : H3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x.a, x.b; 0, 1, x.c; 0, 0, 1]

/-- x.grp.cosets.centre-and-centralisers.22.solution -/
theorem centre22 :
    (∀ (p : ℕ), p.Prime → ∀ (G : Type u) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (Subgroup.center G) = p ∧
      (∀ x : G, x ∉ Subgroup.center G →
        Nat.card (Subgroup.centralizer ({x} : Set G)) = p ^ 2 ∧ Set.ncard {y | IsConj x y} = p) ∧
      (∀ x : G, x ∈ Subgroup.center G → Set.ncard {y | IsConj x y} = 1) ∧
      Nat.card (ConjClasses G) = p ^ 2 + p - 1 ∧
      (Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} : ℚ) / (Nat.card G : ℚ) ^ 2
        = ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3) ∧
    ((2 : ℚ) ^ 2 + 2 - 1) / 2 ^ 3 = 5 / 8 ∧
    Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
    Nat.card (ConjClasses (QuaternionGroup 2)) = 5 ∧
    (Function.Injective H3.mat ∧ (∀ x y : H3, H3.mat (x * y) = H3.mat x * H3.mat y) ∧
      Nat.card H3 = 27 ∧ (¬ ∀ a b : H3, a * b = b * a) ∧ Nat.card (ConjClasses H3) = 11) := by
  refine ⟨fun p hp G _ hG hna => cubeGroup G p hp hG hna, by norm_num, ?_, ?_, ?_⟩
  · rw [classes_count 4 (by norm_num), if_neg (by decide)]
  · have hc : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
    have hna : ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by decide
    exact (cubeGroup _ 2 Nat.prime_two hc hna).2.2.2.1
  · have hc : Nat.card H3 = 27 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hna : ¬ ∀ a b : H3, a * b = b * a := by
      intro h
      exact absurd (h ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) (by decide)
    refine ⟨?_, ?_, hc, hna, (cubeGroup H3 3 Nat.prime_three (hc.trans (by norm_num)) hna).2.2.2.1⟩
    · intro x y h
      have h1 := congrFun (congrFun h 0) 1
      have h2 := congrFun (congrFun h 0) 2
      have h3 := congrFun (congrFun h 1) 2
      simp [H3.mat] at h1 h2 h3
      exact H3.ext h1 h2 h3
    · intro x y
      have e : x * y = ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩ := rfl
      rw [e]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H3.mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### Conjugation 01 -/

/-- x.grp.cosets.conjugation.01.solution -/
theorem conjugation01 :
    -- (a), (b): points 1,2,3,4 are written 0,1,2,3
    ((Equiv.swap 0 1 * Equiv.swap 2 3) * c[0, 2, 3] * (Equiv.swap 0 1 * Equiv.swap 2 3)⁻¹
      = (c[1, 3, 2] : Equiv.Perm (Fin 4))) ∧
    ((c[0, 1, 2] : Equiv.Perm (Fin 4)) * (Equiv.swap 0 1 * Equiv.swap 2 3) * (c[0, 1, 2])⁻¹
      = Equiv.swap 1 2 * Equiv.swap 0 3) ∧
    -- (c)
    (let r : Equiv.Perm (Fin 4) := c[0, 1, 2, 3];
      let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3;
      s * r = r⁻¹ * s ∧ r ^ 4 = 1 ∧ r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s = Equiv.swap 0 2 ∧
      s * r * s⁻¹ = r ^ 3 ∧ r ^ 3 = r⁻¹) ∧
    -- (d)
    (let i : QuaternionGroup 2 := QuaternionGroup.a 1;
      let j : QuaternionGroup 2 := QuaternionGroup.xa 0;
      let k : QuaternionGroup 2 := i * j;
      let m : QuaternionGroup 2 := QuaternionGroup.a 2;
      (i * i = m ∧ j * j = m ∧ k * k = m ∧ m * m = 1 ∧ m ≠ 1) ∧
      (j * k = i ∧ k * i = j ∧ j * i = m * k ∧ k * j = m * i) ∧
      i * j * i⁻¹ = m * j ∧ j * i * j⁻¹ = m * i) ∧
    -- (e)
    (let P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1];
      let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2];
      P⁻¹ = !![1, -1; 0, 1] ∧ P * P⁻¹ = 1 ∧ P⁻¹ * P = 1 ∧ P * A = !![1, 2; 0, 2] ∧
      P * A * P⁻¹ = !![1, 1; 0, 2]) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro r s; decide
  · intro i j k m; decide
  · intro P A
    have hinv : P⁻¹ = !![1, -1; 0, 1] := by
      apply Matrix.inv_eq_right_inv
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hPA : P * A = !![1, 2; 0, 2] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨hinv, ?_, ?_, hPA, ?_⟩
    · rw [hinv]
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hinv]
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hPA, hinv]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

/-! ### Conjugation 03 -/

/-- x.grp.cosets.conjugation.03.solution -/
theorem conjugation03 (G : Type u) [Group G] (g x : G) :
    (∀ k : ℕ,
      (g * x ^ k * g⁻¹) * (g * x * g⁻¹) = g * x ^ k * (g⁻¹ * g) * x * g⁻¹ ∧
      g * x ^ k * (g⁻¹ * g) * x * g⁻¹ = g * x ^ k * 1 * x * g⁻¹ ∧
      g * x ^ k * 1 * x * g⁻¹ = g * x ^ k * x * g⁻¹ ∧
      g * x ^ k * x * g⁻¹ = g * x ^ (k + 1) * g⁻¹) ∧
    (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ ∧
    (∀ m : ℕ, (g * x * g⁻¹) ^ (-(m : ℤ)) = ((g * x * g⁻¹)⁻¹) ^ m ∧
      ((g * x * g⁻¹)⁻¹) ^ m = (g * x⁻¹ * g⁻¹) ^ m ∧
      (g * x⁻¹ * g⁻¹) ^ m = g * (x⁻¹) ^ m * g⁻¹ ∧
      g * (x⁻¹) ^ m * g⁻¹ = g * x ^ (-(m : ℤ)) * g⁻¹) ∧
    (∀ k : ℤ, (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹) := by
  have inv : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
  refine ⟨fun k => ⟨by group, by rw [inv_mul_cancel], by rw [mul_one], ?_⟩, inv, fun m => ?_,
    fun k => conj_zpow⟩
  · rw [pow_succ]; group
  · refine ⟨by rw [zpow_neg, zpow_natCast, inv_pow], by rw [inv], conj_pow, ?_⟩
    rw [zpow_neg, zpow_natCast, inv_pow]

/-! ### Conjugation 04 -/

/-- x.grp.cosets.conjugation.04.solution -/
theorem conjugation04 (G : Type u) [Group G] (H : Subgroup G) :
    let c : G → Set G := fun g => (fun h => g * h * g⁻¹) '' (H : Set G);
    (∀ x y : G, c x = c y ↔ c (y⁻¹ * x) = H) ∧
    ∃ N : Subgroup G, (N : Set G) = {g | c g = H} ∧ H ≤ N ∧
      (∀ x y : G, c x = c y ↔ (x : G ⧸ N) = (y : G ⧸ N)) ∧
      (∃ f : G ⧸ N → Set.range c, (∀ x : G, (f (x : G ⧸ N) : Set G) = c x) ∧
        Function.Bijective f) ∧
      Nat.card (Set.range c) = N.index := by
  intro c
  have mem : ∀ g z : G, z ∈ c g ↔ g⁻¹ * z * g ∈ H := by
    intro g z
    constructor
    · rintro ⟨h, hh, rfl⟩
      have : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rw [this]; exact hh
    · intro h
      exact ⟨_, h, by group⟩
  have shift : ∀ x y : G, c x = c y ↔ c (y⁻¹ * x) = H := by
    intro x y
    have e : ∀ z : G, (y⁻¹ * x)⁻¹ * z * (y⁻¹ * x) = x⁻¹ * (y * z * y⁻¹) * x := by
      intro z; group
    constructor
    · intro h
      ext z
      rw [mem, e, ← mem, h, mem]
      have : y⁻¹ * (y * z * y⁻¹) * y = z := by group
      rw [this]; rfl
    · intro h
      ext z
      have h' := Set.ext_iff.1 h (y⁻¹ * z * y)
      rw [mem, e] at h'
      have : y * (y⁻¹ * z * y) * y⁻¹ = z := by group
      rw [this] at h'
      rw [mem, mem]; exact h'
  have one : c 1 = H := by
    ext z; rw [mem]; simp
  have comp : ∀ g k : G, c (g * k) = (fun h => g * h * g⁻¹) '' c k := by
    intro g k
    simp only [c, Set.image_image]
    congr 1
    funext h
    group
  let N : Subgroup G :=
    { carrier := {g | c g = H}
      one_mem' := one
      mul_mem' := by
        intro g k (hg : c g = H) (hk : c k = H)
        change c (g * k) = H
        rw [comp, hk]; exact hg
      inv_mem' := by
        intro g (hg : c g = H)
        change c g⁻¹ = H
        have h1 := comp g⁻¹ g
        rw [inv_mul_cancel, one, hg] at h1
        exact h1.symm }
  have le : H ≤ N := by
    intro h hh
    change c h = H
    ext z
    rw [mem]
    exact ⟨fun hz => by
      have : z = h * (h⁻¹ * z * h) * h⁻¹ := by group
      rw [this]; exact H.mul_mem (H.mul_mem hh hz) (H.inv_mem hh),
      fun hz => H.mul_mem (H.mul_mem (H.inv_mem hh) hz) hh⟩
  have cos : ∀ x y : G, c x = c y ↔ (x : G ⧸ N) = (y : G ⧸ N) := by
    intro x y
    rw [shift, eq_comm (a := (x : G ⧸ N)), QuotientGroup.eq]
    rfl
  have hf : ∃ f : G ⧸ N → Set.range c, (∀ x : G, (f (x : G ⧸ N) : Set G) = c x) ∧
      Function.Bijective f := by
    refine ⟨Quotient.lift (fun g : G => (⟨c g, g, rfl⟩ : Set.range c))
      (fun a b hab => Subtype.ext ((cos a b).2 (Quotient.sound hab))), fun _ => rfl, ?_, ?_⟩
    · intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b => intro e; exact (cos a b).1 (congrArg Subtype.val e)
    · rintro ⟨s, g, rfl⟩
      exact ⟨(g : G ⧸ N), rfl⟩
  refine ⟨shift, N, rfl, le, cos, hf, ?_⟩
  obtain ⟨f, _, hb⟩ := hf
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm

/-! ### Conjugation 05 -/

theorem conjPowNat (G : Type*) [Group G] (a x : G) (t : ℤ) (h : a * x * a⁻¹ = x ^ t) (k : ℕ) :
    a ^ k * x * (a ^ k)⁻¹ = x ^ (t ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * x * (a ^ (k + 1))⁻¹ = a * (a ^ k * x * (a ^ k)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
      _ = (a * x * a⁻¹) ^ (t ^ k) := by rw [ih, conj_zpow]
      _ = x ^ (t ^ (k + 1)) := by rw [h, ← zpow_mul, pow_succ']

theorem conjUnit (G : Type*) [Group G] (a x : G) (t : ℤˣ) (h : a * x * a⁻¹ = x ^ (t : ℤ))
    (k : ℤ) : a ^ k * x * a ^ (-k) = x ^ ((t ^ k : ℤˣ) : ℤ) := by
  have ht : (t : ℤ) * t = 1 := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  have h1 : x = (a⁻¹ * x * a) ^ (t : ℤ) := by
    have e : (a⁻¹ * x * a) ^ (t : ℤ) = a⁻¹ * x ^ (t : ℤ) * a := by
      have := conj_zpow (i := (t : ℤ)) (a := a⁻¹) (b := x)
      rwa [inv_inv] at this
    rw [e, ← h]; group
  have h2 : a⁻¹ * x * (a⁻¹)⁻¹ = x ^ (t : ℤ) := by
    rw [inv_inv]
    conv_rhs => rw [h1]
    rw [← zpow_mul, ht, zpow_one]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := conjPowNat G a x _ h m
    rw [zpow_neg, zpow_natCast, zpow_natCast, this, Units.val_pow_eq_pow_val]
  · have := conjPowNat G a⁻¹ x _ h2 m
    rw [neg_neg]
    simp only [zpow_neg, zpow_natCast]
    rw [← inv_pow a, show a ^ m = (a⁻¹ ^ m)⁻¹ by rw [inv_pow, inv_inv], this]
    rw [Int.units_inv_eq_self, Units.val_pow_eq_pow_val]

theorem conjFinite (G : Type*) [Group G] (a x : G) (t : ℤ) (h : a * x * a⁻¹ = x ^ t)
    (hx : IsOfFinOrder x) :
    orderOf (x ^ t) = orderOf x ∧ Int.gcd (orderOf x) t = 1 ∧
      ∃ u : ℤ, t * u ≡ 1 [ZMOD (orderOf x)] := by
  have h1 : orderOf (x ^ t) = orderOf x := by
    rw [← h]
    exact orderOf_injective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective x
  have h2 : Int.gcd (orderOf x) t = 1 := by
    have hn : 0 < orderOf x := hx.orderOf_pos
    by_cases ht : t = 0
    · have hx1 : x = 1 := by
        rw [ht, zpow_zero] at h
        have := congrArg (fun z => a⁻¹ * z * a) h
        simpa [mul_assoc] using this
      simp [ht, hx1, Int.gcd]
    have h3 : orderOf (x ^ t.natAbs) = orderOf x := by
      rcases Int.natAbs_eq t with e | e
      · rw [← zpow_natCast, ← e, h1]
      · have e' : (t.natAbs : ℤ) = -t := by omega
        rw [← zpow_natCast, e', zpow_neg, orderOf_inv, h1]
    rw [orderOf_pow' x (by omega : t.natAbs ≠ 0)] at h3
    have h5 := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf x) t.natAbs)
    rw [h3] at h5
    have h4 : Nat.gcd (orderOf x) t.natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left hn (by rw [h5, mul_one])
    simpa [Int.gcd] using h4
  refine ⟨h1, h2, Int.gcdB (orderOf x) t, ?_⟩
  have := Int.gcd_eq_gcd_ab (orderOf x) t
  rw [h2] at this
  rw [Int.modEq_iff_dvd]
  exact ⟨Int.gcdA (orderOf x) t, by push_cast at this; linear_combination this⟩

theorem conjFiniteInv (G : Type*) [Group G] (a x : G) (t u : ℤ) (h : a * x * a⁻¹ = x ^ t)
    (hu : t * u ≡ 1 [ZMOD (orderOf x)]) :
    a⁻¹ * x * a = x ^ u ∧ ∀ k : ℕ, (a⁻¹) ^ k * x * a ^ k = x ^ (u ^ k) := by
  have h1 : a * x ^ u * a⁻¹ = x := by
    rw [← conj_zpow, h, ← zpow_mul]
    conv_rhs => rw [← zpow_one x]
    exact zpow_eq_zpow_iff_modEq.2 hu
  have h2 : a⁻¹ * x * a = x ^ u := by
    conv_lhs => rw [← h1]
    group
  refine ⟨h2, fun k => ?_⟩
  have := conjPowNat G a⁻¹ x u (by rw [inv_inv]; exact h2) k
  rwa [inv_pow, inv_inv, ← inv_pow] at this

/-- x.grp.cosets.conjugation.05.solution -/
theorem conjugation05 :
    -- the statement is false
    (¬ ∀ (G : Type) [Group G] (a x : G) (t : ℤ), a * x * a⁻¹ = x ^ t →
      ∀ k : ℤ, a ^ k * x * a ^ (-k) ∈ Subgroup.zpowers x) ∧
    (∀ (G : Type u) [Group G] (a x : G) (t : ℤ), a * x * a⁻¹ = x ^ t →
      (∀ k : ℕ, a ^ k * x * (a ^ k)⁻¹ = x ^ (t ^ k)) ∧
      ((∀ k : ℤ, a ^ k * x * a ^ (-k) ∈ Subgroup.zpowers x) ↔
        IsOfFinOrder x ∨ t = 1 ∨ t = -1) ∧
      (¬ IsOfFinOrder x → t ≠ 1 → t ≠ -1 → a⁻¹ * x * a ∉ Subgroup.zpowers x) ∧
      (¬ IsOfFinOrder x → ∀ s : ℤ, a⁻¹ * x * a = x ^ s → t * s = 1) ∧
      (IsOfFinOrder x → orderOf (x ^ t) = orderOf x ∧ Int.gcd (orderOf x) t = 1 ∧
        (∃ s : ℤ, t * s ≡ 1 [ZMOD (orderOf x)]) ∧
        ∀ s : ℤ, t * s ≡ 1 [ZMOD (orderOf x)] →
          a⁻¹ * x * a = x ^ s ∧ ∀ k : ℕ, (a⁻¹) ^ k * x * a ^ k = x ^ (s ^ k))) ∧
    (∀ (G : Type u) [Group G] (a x : G) (t : ℤˣ), a * x * a⁻¹ = x ^ (t : ℤ) →
      a⁻¹ * x * a = x ^ (t : ℤ) ∧
      ∀ k : ℤ, a ^ k * x * a ^ (-k) = x ^ ((t ^ k : ℤˣ) : ℤ)) ∧
    -- the affine witness
    (let a : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero;
      let x : Equiv.Perm ℚ := Equiv.addRight 1;
      a * x * a⁻¹ = x ^ (2 : ℤ) ∧ (∀ q, (a⁻¹ * x * a) q = q + 1 / 2) ∧
      (∀ (m : ℤ) q, (x ^ m) q = q + m) ∧ a⁻¹ * x * a ∉ Subgroup.zpowers x) ∧
    -- the infinite dihedral instance
    (let a : Equiv.Perm ℚ := Equiv.neg ℚ;
      let x : Equiv.Perm ℚ := Equiv.addRight 1;
      ¬ IsOfFinOrder x ∧ a * x * a⁻¹ = x⁻¹ ∧
      ∀ k : ℤ, a ^ k * x * a ^ (-k) = x ^ (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) ∧
    -- the group of order 21
    (let a : Equiv.Perm (ZMod 7) := ⟨fun q => 2 * q, fun q => 4 * q, by decide, by decide⟩;
      let x : Equiv.Perm (ZMod 7) := Equiv.addRight 1;
      (∀ q, a q = 2 * q) ∧ (∀ q, x q = q + 1) ∧ a * x * a⁻¹ = x ^ 2 ∧
      Nat.card (Subgroup.closure ({a, x} : Set (Equiv.Perm (ZMod 7)))) = 21 ∧
      (2 : ℤ) * 4 ≡ 1 [ZMOD 7] ∧ orderOf x = 7 ∧
      ∀ k < 7, (a⁻¹) ^ k * x * a ^ k = x ^ (4 ^ k)) := by
  have zp : ∀ (m : ℤ) (q : ℚ), ((Equiv.addRight (1 : ℚ)) ^ m) q = q + m := by
    intro m q
    rw [Equiv.zsmul_addRight]
    simp
  have inf : ¬ IsOfFinOrder (Equiv.addRight (1 : ℚ)) := by
    intro h
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have := congrArg (fun f : Equiv.Perm ℚ => f 0) e
    rw [← zpow_natCast] at this
    simp only [zp, Equiv.Perm.one_apply, zero_add, Int.cast_natCast, Nat.cast_eq_zero] at this
    omega
  have gen : ∀ (G : Type u) [Group G] (a x : G) (t : ℤ), a * x * a⁻¹ = x ^ t →
      (¬ IsOfFinOrder x → ∀ s : ℤ, a⁻¹ * x * a = x ^ s → t * s = 1) := by
    intro G _ a x t h hx s hs
    have h1 : x = x ^ (t * s) := by
      have e : a * x ^ s * a⁻¹ = x := by rw [← hs]; group
      conv_lhs => rw [← e]
      rw [← conj_zpow, h, ← zpow_mul]
    have h2 := injective_zpow_iff_not_isOfFinOrder.2 hx (a₁ := 1) (a₂ := t * s) (by
      simpa using h1)
    exact h2.symm
  have affine : (let a : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero;
      let x : Equiv.Perm ℚ := Equiv.addRight 1;
      a * x * a⁻¹ = x ^ (2 : ℤ) ∧ (∀ q, (a⁻¹ * x * a) q = q + 1 / 2) ∧
      (∀ (m : ℤ) q, (x ^ m) q = q + m) ∧ a⁻¹ * x * a ∉ Subgroup.zpowers x) := by
    intro a x
    have av : ∀ q : ℚ, a q = 2 * q := fun _ => rfl
    have ai : ∀ q : ℚ, a⁻¹ q = q / 2 := by
      intro q
      rw [Equiv.Perm.inv_eq_iff_eq, av]; ring
    have xv : ∀ q : ℚ, x q = q + 1 := fun _ => rfl
    have c2 : ∀ q, (a⁻¹ * x * a) q = q + 1 / 2 := by
      intro q
      simp only [Equiv.Perm.mul_apply, av, xv, ai]; ring
    refine ⟨?_, c2, zp, ?_⟩
    · refine Equiv.ext fun q => ?_
      rw [zp]
      simp only [Equiv.Perm.mul_apply, av, xv, ai]; push_cast; ring
    · rintro ⟨m, hm⟩
      have := congrArg (fun f : Equiv.Perm ℚ => f 0) hm
      simp only [c2, x, zp, zero_add] at this
      have h2 : ((2 * m : ℤ) : ℚ) = 1 := by push_cast; linarith
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega
  refine ⟨?_, ?_, ?_, affine, ?_, ?_⟩
  · intro h
    have hw := h (Equiv.Perm ℚ) _ _ 2 affine.1 (-1)
    rw [neg_neg, zpow_neg, zpow_one] at hw
    exact affine.2.2.2 hw
  · intro G _ a x t h
    have key : ¬ IsOfFinOrder x → t ≠ 1 → t ≠ -1 → a⁻¹ * x * a ∉ Subgroup.zpowers x := by
      intro hx h1 h2 hm
      obtain ⟨s, hs⟩ := hm
      have := gen G a x t h hx s hs.symm
      rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h3 | h3
      · exact h1 h3
      · exact h2 h3
    refine ⟨conjPowNat G a x t h, ⟨?_, ?_⟩, key, gen G a x t h, ?_⟩
    · intro hall
      by_contra hc
      rw [not_or, not_or] at hc
      have := hall (-1)
      rw [neg_neg, zpow_neg, zpow_one] at this
      exact key hc.1 hc.2.1 hc.2.2 this
    · intro hc k
      rcases hc with hx | ht
      · obtain ⟨_, _, s, hs⟩ := conjFinite G a x t h hx
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
        · rw [zpow_neg, zpow_natCast, conjPowNat G a x t h]
          exact Subgroup.zpow_mem_zpowers _ _
        · rw [neg_neg, zpow_neg, zpow_natCast, ← inv_pow,
            (conjFiniteInv G a x t s h hs).2]
          exact Subgroup.zpow_mem_zpowers _ _
      · have : ∃ v : ℤˣ, (v : ℤ) = t := by
          rcases ht with rfl | rfl
          exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
        obtain ⟨v, rfl⟩ := this
        rw [conjUnit G a x v h]
        exact Subgroup.zpow_mem_zpowers _ _
    · intro hx
      obtain ⟨h1, h2, h3⟩ := conjFinite G a x t h hx
      exact ⟨h1, h2, h3, fun s hs => conjFiniteInv G a x t s h hs⟩
  · intro G _ a x t h
    have h2 := conjUnit G a x t h (-1)
    have h3 := conjUnit G a x t h
    refine ⟨?_, h3⟩
    rw [neg_neg, zpow_neg, zpow_one, zpow_neg, zpow_one, Int.units_inv_eq_self] at h2
    exact h2
  · intro a x
    have h : a * x * a⁻¹ = x ^ (((-1 : ℤˣ)) : ℤ) := by
      rw [mul_inv_eq_iff_eq_mul]
      rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      refine Equiv.ext fun q => ?_
      simp only [Equiv.Perm.mul_apply]
      have e : ∀ z : ℚ, x⁻¹ z = z - 1 := by
        intro z
        rw [Equiv.Perm.inv_eq_iff_eq]
        change z = z - 1 + 1
        ring
      rw [e]
      change -(q + 1) = -q - 1
      ring
    refine ⟨inf, ?_, conjUnit _ a x (-1) h⟩
    rw [h, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  · intro a x
    have h1 : a * x * a⁻¹ = x ^ 2 := by decide
    have ho : orderOf x = 7 := by
      have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨fun _ => rfl, fun _ => rfl, h1, ?_, by decide, ho, by decide +kernel⟩
    -- the group generated is the set of maps q ↦ 2^i q + b
    have ha3 : a ^ 3 = 1 := by decide
    have hx7 : x ^ 7 = 1 := by decide
    let f : Fin 7 × Fin 3 → Equiv.Perm (ZMod 7) := fun p => x ^ (p.1 : ℕ) * a ^ (p.2 : ℕ)
    have finj : Function.Injective f := by
      have : ∀ p q : Fin 7 × Fin 3, f p = f q → p = q := by decide +kernel
      exact this
    have fx : ∀ p : Fin 7 × Fin 3, ∃ q, x * f p = f q := by decide +kernel
    have fa : ∀ p : Fin 7 × Fin 3, ∃ q, a * f p = f q := by decide +kernel
    have set_eq : (Subgroup.closure ({a, x} : Set (Equiv.Perm (ZMod 7))) : Set (Equiv.Perm (ZMod 7)))
        = Set.range f := by
      apply Set.Subset.antisymm
      · intro g hg
        have : ∀ h ∈ Set.range f, g * h ∈ Set.range f := by
          induction hg using Subgroup.closure_induction_left with
          | one => intro h hh; simpa using hh
          | mul_left y hy z _ ih =>
            intro h hh
            obtain ⟨p, hp⟩ := ih h hh
            rw [mul_assoc, ← hp]
            rcases hy with rfl | hy
            · obtain ⟨q, hq⟩ := fa p; exact ⟨q, hq.symm⟩
            · rw [Set.mem_singleton_iff] at hy; rw [hy]
              obtain ⟨q, hq⟩ := fx p; exact ⟨q, hq.symm⟩
          | inv_mul_cancel y hy z _ ih =>
            intro h hh
            obtain ⟨p, hp⟩ := ih h hh
            rw [mul_assoc, ← hp]
            have pw : ∀ (w : Equiv.Perm (ZMod 7)), (∀ p, ∃ q, w * f p = f q) →
                ∀ (m : ℕ) (p), ∃ q, w ^ m * f p = f q := by
              intro w hw m
              induction m with
              | zero => intro p; exact ⟨p, by simp⟩
              | succ m ihm =>
                intro p
                obtain ⟨q, hq⟩ := hw p
                obtain ⟨q', hq'⟩ := ihm q
                exact ⟨q', by rw [pow_succ, mul_assoc, hq, hq']⟩
            rcases hy with hy | hy
            · rw [hy, inv_eq_of_mul_eq_one_right (show a * a ^ 2 = 1 by rw [← pow_succ']; exact ha3)]
              obtain ⟨q, hq⟩ := pw a fa 2 p; exact ⟨q, hq.symm⟩
            · rw [Set.mem_singleton_iff] at hy
              rw [hy, inv_eq_of_mul_eq_one_right (show x * x ^ 6 = 1 by rw [← pow_succ']; exact hx7)]
              obtain ⟨q, hq⟩ := pw x fx 6 p; exact ⟨q, hq.symm⟩
        have := this 1 ⟨(0, 0), by simp [f]⟩
        rwa [mul_one] at this
      · rintro _ ⟨p, rfl⟩
        exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
          (pow_mem (Subgroup.subset_closure (by simp)) _)
    rw [← SetLike.coe_sort_coe, set_eq, Nat.card_range_of_injective finj]
    simp

/-! ### Conjugation 07 -/

lemma commute_of_card_lt_six (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hc
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    rw [Subsingleton.elim a b]
  · exact cyc 2 Nat.prime_two h2
  · exact cyc 3 Nat.prime_three h3
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (by rw [h4]; norm_num)).mul_comm a b
  · exact cyc 5 (by norm_num) h5

/-- x.grp.cosets.conjugation.07.solution -/
theorem conjugation07 :
    (∀ (G : Type u) [Group G] (a b c : G),
      a⁻¹ * (a * b * c) * a = b * c * a ∧ c * (a * b * c) * c⁻¹ = c * a * b ∧
      IsConj (a * b * c) (b * c * a) ∧ IsConj (a * b * c) (c * a * b) ∧
      IsConj (b * c * a) (c * a * b) ∧ b * a = a⁻¹ * (a * b) * a) ∧
    (∀ (G : Type u) [CommGroup G] (a b c : G), a * b * c = a * c * b) ∧
    (∀ (G : Type u) [Group G] (x : G), IsConj 1 x ↔ x = 1) ∧
    (∀ (G : Type u) [Group G] (a b : G),
      a * b * (a * b)⁻¹ = 1 ∧ a * (a * b)⁻¹ * b = a * b⁻¹ * a⁻¹ * b ∧
      (a * (a * b)⁻¹ * b = 1 ↔ Commute a b⁻¹) ∧
      (¬ Commute a b → ¬ IsConj (a * b * (a * b)⁻¹) (a * (a * b)⁻¹ * b))) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
       let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
       let c : Equiv.Perm (Fin 3) := c[0, 1, 2];
       c = (a * b)⁻¹ ∧ c = b⁻¹ * a⁻¹ ∧ c = b * a ∧ a * b * c = 1 ∧ a * c * b = c[0, 1, 2] ∧
       ¬ IsConj (a * b * c) (a * c * b))) := by
  have one : ∀ (G : Type u) [Group G] (x : G), IsConj 1 x ↔ x = 1 := by
    intro G _ x
    rw [isConj_one_right]
  have key : ∀ (G : Type u) [Group G] (a b : G),
      (a * (a * b)⁻¹ * b = 1 ↔ Commute a b⁻¹) := by
    intro G _ a b
    have e : a * (a * b)⁻¹ * b = (a * b⁻¹) * (b⁻¹ * a)⁻¹ := by group
    rw [e, mul_inv_eq_one]; rfl
  refine ⟨?_, ?_, one, ?_, ?_, ?_, ?_⟩
  · intro G _ a b c
    have h1 : a⁻¹ * (a * b * c) * a = b * c * a := by group
    have h2 : c * (a * b * c) * c⁻¹ = c * a * b := by group
    have i1 : IsConj (a * b * c) (b * c * a) := isConj_iff.2 ⟨a⁻¹, by rw [inv_inv]; exact h1⟩
    have i2 : IsConj (a * b * c) (c * a * b) := isConj_iff.2 ⟨c, h2⟩
    exact ⟨h1, h2, i1, i2, i1.symm.trans i2, by group⟩
  · intro G _ a b c
    rw [mul_assoc, mul_assoc, mul_comm b c]
  · intro G _ a b
    refine ⟨mul_inv_cancel _, by group, key G a b, fun hn h => hn ?_⟩
    rw [mul_inv_cancel, one] at h
    have := (key G a b).1 h
    simpa using this.inv_right
  · intro G _ _ h a b
    exact commute_of_card_lt_six G h a b
  · rw [Nat.card_eq_fintype_card]; decide
  · intro a b c
    have h1 : a * b * c = 1 := by decide
    have h2 : a * c * b = c[0, 1, 2] := by decide
    refine ⟨by decide, by decide, by decide, h1, h2, fun h => ?_⟩
    rw [h1, isConj_one_right, h2] at h
    exact absurd h (by decide)

/-! ### Conjugation 09 -/

/-- x.grp.cosets.conjugation.09.solution -/
theorem conjugation09 :
    -- (a) true
    (∀ n : ℕ, 3 ≤ n →
      (∀ k : ZMod n, (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.r k
          * (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r k)⁻¹) ∧
      (∀ k : ZMod n, orderOf (rs n k) = 2 ∧ (rs n k)⁻¹ = rs n k) ∧
      ∀ g : DihedralGroup n, IsConj g g⁻¹) ∧
    -- (b) false
    (let x : Equiv.Perm (Fin 4) := c[0, 1, 2];
      let y : Equiv.Perm (Fin 4) := c[0, 2, 1];
      (∀ σ : Equiv.Perm (Fin 4), σ * x * σ⁻¹ = y ↔
        σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1) ∧
      (∀ σ : Equiv.Perm (Fin 4), σ * x * σ⁻¹ = y → Equiv.Perm.sign σ = -1) ∧
      ∃ hx : x ∈ alternatingGroup (Fin 4), ∃ hy : y ∈ alternatingGroup (Fin 4),
        ¬ IsConj (⟨x, hx⟩ : alternatingGroup (Fin 4)) ⟨y, hy⟩) ∧
    -- (c) false
    ((∀ (σ τ : Equiv.Perm (Fin 4)) (i : Fin 4), τ i = i ↔ (σ * τ * σ⁻¹) (σ i) = σ i) ∧
      let u : Equiv.Perm (Fin 4) := Equiv.swap 0 1;
      let v : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3;
      orderOf u = 2 ∧ orderOf v = 2 ∧ (Finset.univ.filter (fun i => u i = i)).card = 2 ∧
      (Finset.univ.filter (fun i => v i = i)).card = 0 ∧ ¬ IsConj u v) ∧
    ¬ (∀ a b : Equiv.Perm (Fin 4), orderOf a = orderOf b → IsConj a b) := by
  have ha : ∀ n : ℕ, 3 ≤ n →
      (∀ k : ZMod n, (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.r k
          * (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r k)⁻¹) ∧
      (∀ k : ZMod n, orderOf (rs n k) = 2 ∧ (rs n k)⁻¹ = rs n k) ∧
      ∀ g : DihedralGroup n, IsConj g g⁻¹ := by
    intro n _
    have h1 : ∀ k : ZMod n, (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.r k
        * (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r k)⁻¹ := by
      intro k
      rw [conj_sr_r, DihedralGroup.inv_r]
    have h2 : ∀ k : ZMod n, orderOf (rs n k) = 2 ∧ (rs n k)⁻¹ = rs n k := by
      intro k
      rw [rs_eq]
      exact ⟨DihedralGroup.orderOf_sr _, DihedralGroup.inv_sr _⟩
    refine ⟨h1, h2, fun g => ?_⟩
    cases g with
    | r k => exact isConj_iff.2 ⟨_, h1 k⟩
    | sr k => rw [DihedralGroup.inv_sr]
  have hu : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = 2 := orderOf_eq_prime (by decide)
    (by decide)
  have hv : orderOf (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have nc : ¬ IsConj (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (Equiv.swap 0 1 * Equiv.swap 2 3) := by
    rw [isConj_iff]; decide
  refine ⟨ha, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    have h1 : ∀ σ : Equiv.Perm (Fin 4), σ * x * σ⁻¹ = y ↔
        σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 := by
      simp only [x, y]; decide +kernel
    have h2 : ∀ σ : Equiv.Perm (Fin 4), σ * x * σ⁻¹ = y → Equiv.Perm.sign σ = -1 := by
      intro σ h
      rcases (h1 σ).1 h with rfl | rfl | rfl <;> decide
    have hx : x ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have hy : y ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    refine ⟨h1, h2, hx, hy, fun h => ?_⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have h3 := h2 c.1 (congrArg Subtype.val hc)
    rw [Equiv.Perm.mem_alternatingGroup.1 c.2] at h3
    exact absurd h3 (by decide)
  · intro σ τ i
    simp [Equiv.Perm.mul_apply]
  · intro u v
    exact ⟨hu, hv, by decide, by decide, nc⟩
  · intro h
    exact nc (h _ _ (hu.trans hv.symm))

end Arche.Lessons.Sol.L1.B35
