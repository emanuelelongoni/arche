import Mathlib

/-!
Certificates for worked solutions of exercises on posets and order isomorphisms of subgroup posets.
-/

namespace Arche.Lessons.Sol.L2.B26

universe u v

open scoped commutatorElement

/-! ## Helpers -/

/-- Finsets closed under the product: a computable model of the subgroups of a finite group. -/
abbrev T (G : Type*) [Group G] [DecidableEq G] :=
  {s : Finset G // (1 : G) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s}

noncomputable def tEquiv (G : Type*) [Group G] [DecidableEq G] [Finite G] : T G ≃o Subgroup G := by
  classical
  have := Fintype.ofFinite G
  refine
    { toFun := fun s =>
        (⟨⟨⟨(s.1 : Set G), fun ha hb => s.2.2 _ ha _ hb⟩, s.2.1⟩, fun {x} hx => by
          have hx' : x ∈ s.1 := hx
          have hp : ∀ n : ℕ, x ^ n ∈ s.1 := by
            intro n
            induction n with
            | zero => simpa using s.2.1
            | succ n ih => rw [pow_succ]; exact s.2.2 _ ih _ hx'
          have h1 : x⁻¹ = x ^ (orderOf x - 1) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
          show x⁻¹ ∈ s.1
          rw [h1]; exact hp _⟩ : Subgroup G)
      invFun := fun H =>
        ⟨Finset.univ.filter (· ∈ H), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨H.one_mem, fun a ha b hb => H.mul_mem ha hb⟩⟩
      left_inv := fun s => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      right_inv := fun H => by
        ext x
        show x ∈ Finset.univ.filter (· ∈ H) ↔ x ∈ H
        simp
      map_rel_iff' := Iff.rfl }

lemma mem_tEquiv {G : Type*} [Group G] [DecidableEq G] [Finite G] (s : T G) (x : G) :
    x ∈ tEquiv G s ↔ x ∈ s.1 := Iff.rfl

lemma atom_iff_prime {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    IsAtom H ↔ (Nat.card H).Prime := by
  constructor
  · intro h
    have h1 : Nat.card H ≠ 1 := fun h1 => h.1 (Subgroup.card_eq_one.1 h1)
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hd
    have hx' : orderOf (x : G) = r := by rw [Subgroup.orderOf_coe]; exact hx
    have hle : Subgroup.zpowers (x : G) ≤ H := Subgroup.zpowers_le.2 x.2
    rcases h.le_iff.1 hle with hb | he
    · rw [Subgroup.zpowers_eq_bot] at hb
      rw [hb, orderOf_one] at hx'
      exact absurd hx'.symm hr.ne_one
    · rw [← he, Nat.card_zpowers, hx']; exact hr
  · intro hp
    refine ⟨fun h => ?_, fun K hK => ?_⟩
    · rw [h, Subgroup.card_bot] at hp; exact Nat.not_prime_one hp
    · rcases (Nat.dvd_prime hp).1 (Subgroup.card_dvd_of_le hK.le) with h1 | h1
      · exact Subgroup.card_eq_one.1 h1
      · exact absurd (Subgroup.eq_of_le_of_card_ge hK.le h1.ge) hK.ne

lemma zpowers_of_card_prime {G : Type*} [Group G] [Finite G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (h : Nat.card H = p) : ∃ g : G, orderOf g = p ∧ H = Subgroup.zpowers g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p (by rw [h])
  have hx' : orderOf (x : G) = p := by rw [Subgroup.orderOf_coe]; exact hx
  refine ⟨x, hx', ?_⟩
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x.2)
    (by rw [Nat.card_zpowers, hx', h])).symm

lemma card_subgroups_mul {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) = Nat.card {g : G // orderOf g = p} := by
  classical
  have key : ∀ H : {H : Subgroup G // Nat.card H = p}, ∀ x : {x : H.1 // x ≠ 1},
      orderOf (x.1 : G) = p := by
    intro H x
    have : Fact p.Prime := ⟨hp⟩
    rw [Subgroup.orderOf_coe]
    apply orderOf_eq_prime _ x.2
    have := pow_card_eq_one' (G := H.1) (x := x.1)
    rwa [H.2] at this
  let f : (Σ H : {H : Subgroup G // Nat.card H = p}, {x : H.1 // x ≠ 1}) →
      {g : G // orderOf g = p} := fun y => ⟨(y.2.1 : G), key y.1 y.2⟩
  have hz : ∀ (H : {H : Subgroup G // Nat.card H = p}) (x : {x : H.1 // x ≠ 1}),
      H.1 = Subgroup.zpowers (x.1 : G) := by
    intro H x
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x.1.2)
      (by rw [Nat.card_zpowers, key H x, H.2])).symm
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨H, x⟩ ⟨K, y⟩ h
      have h' : (x.1 : G) = (y.1 : G) := congrArg Subtype.val h
      have hHK : H = K := Subtype.ext (by rw [hz H x, hz K y, h'])
      subst hHK
      have : x = y := Subtype.ext (Subtype.ext h')
      rw [this]
    · rintro ⟨g, hg⟩
      have hg1 : g ≠ 1 := by
        rintro rfl
        rw [orderOf_one] at hg
        exact hp.ne_one hg.symm
      refine ⟨⟨⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg]⟩,
        ⟨⟨g, Subgroup.mem_zpowers g⟩, fun h => hg1 (congrArg Subtype.val h)⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have := Fintype.ofFinite {H : Subgroup G // Nat.card H = p}
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  have hc : ∀ H : {H : Subgroup G // Nat.card H = p}, Nat.card {x : H.1 // x ≠ 1} = p - 1 := by
    intro H
    have := Fintype.ofFinite H.1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, H.2]
  simp [hc, Finset.sum_const, Finset.card_univ]

/-! ## Posets -/

/-- Divisors of `n` that are upper bounds of `S`. -/
def ub (n : ℕ) (S : Finset ℕ) : Finset ℕ := n.divisors.filter (fun u => ∀ s ∈ S, s ∣ u)
def lb (n : ℕ) (S : Finset ℕ) : Finset ℕ := n.divisors.filter (fun u => ∀ s ∈ S, u ∣ s)
def covers (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter (fun x => x.1 ≠ x.2 ∧ x.1 ∣ x.2 ∧
    ∀ c ∈ n.divisors, x.1 ∣ c → c ∣ x.2 → c = x.1 ∨ c = x.2)

/-- x.grp.order.poset.02.solution -/
theorem poset02 :
    covers 36 = {(1,2), (1,3), (2,4), (2,6), (3,6), (3,9), (4,12), (6,12), (6,18), (9,18),
      (12,36), (18,36)} ∧ (covers 36).card = 12 ∧
    (ub 36 {4,6} = {12,36} ∧ lb 36 {4,6} = {1,2} ∧ (12 ∈ ub 36 {4,6} ∧ ∀ u ∈ ub 36 {4,6}, 12 ∣ u)
      ∧ (2 ∈ lb 36 {4,6} ∧ ∀ l ∈ lb 36 {4,6}, l ∣ 2)) ∧
    (ub 36 {4,9} = {36} ∧ lb 36 {4,9} = {1} ∧ (36 ∈ ub 36 {4,9} ∧ ∀ u ∈ ub 36 {4,9}, 36 ∣ u)
      ∧ (1 ∈ lb 36 {4,9} ∧ ∀ l ∈ lb 36 {4,9}, l ∣ 1)) ∧
    (ub 36 {2,3,4} = {12,36} ∧ lb 36 {2,3,4} = {1} ∧
      (12 ∈ ub 36 {2,3,4} ∧ ∀ u ∈ ub 36 {2,3,4}, 12 ∣ u)
      ∧ (1 ∈ lb 36 {2,3,4} ∧ ∀ l ∈ lb 36 {2,3,4}, l ∣ 1)) ∧
    ((ub 36 {4,6}).erase 12 = {36} ∧ (36 ∈ (ub 36 {4,6}).erase 12 ∧
      ∀ u ∈ (ub 36 {4,6}).erase 12, 36 ∣ u)) ∧
    (covers 30).card = 12 ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun S => ∏ x ∈ S, x) = Nat.divisors 30 ∧
      ∀ S ∈ ({2,3,5} : Finset ℕ).powerset, ∀ R ∈ ({2,3,5} : Finset ℕ).powerset,
        (S ⊆ R ↔ (∏ x ∈ S, x) ∣ (∏ x ∈ R, x))) := by
  decide

/-- x.grp.order.poset.04.solution -/
theorem poset04 :
    (∀ (P : Type u) [PartialOrder P], IsAntichain (· ≤ ·) {m : P | IsMax m}) ∧
    (¬ ∀ (P : Type) [PartialOrder P], (∃ g : P, IsTop g) → ∀ x y : P, x ≤ y ∨ y ≤ x) ∧
    (¬ ∀ (P : Type) [PartialOrder P] [Nonempty P], ∃ m : P, IsMin m) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P] [Nonempty P], ∃ m : P, IsMin m) ∧
    (∀ (P : Type u) [PartialOrder P] (S : Set P),
      (∀ a : S, (a : P) ≤ a) ∧ (∀ a b : S, (a : P) ≤ b → (b : P) ≤ a → a = b) ∧
      (∀ a b c : S, (a : P) ≤ b → (b : P) ≤ c → (a : P) ≤ c)) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P], (∃! m : P, IsMin m) → ∃ l : P, IsBot l) ∧
    -- the witness for (b): the subsets of a two-element set
    (IsTop (Finset.univ : Finset (Fin 2)) ∧ ¬ ({0} : Finset (Fin 2)) ≤ {1} ∧
      ¬ ({1} : Finset (Fin 2)) ≤ {0}) ∧
    -- the witness for (c): the integers
    ((∀ n : ℤ, n - 1 < n) ∧ ∀ m : ℤ, ¬ IsMin m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun s => Finset.subset_univ s, by decide, by decide⟩,
    fun n => sub_one_lt n, fun m => not_isMin m⟩
  · intro P _ a ha b hb hne hab
    exact hne (le_antisymm hab (ha hab))
  · intro h
    have := h (Finset (Fin 2)) ⟨Finset.univ, fun s => Finset.subset_univ s⟩ {0} {1}
    revert this; decide
  · intro h
    obtain ⟨m, hm⟩ := h ℤ
    exact not_isMin m hm
  · intro P _ _ _
    obtain ⟨m, _, hm⟩ := Set.Finite.exists_minimal (Set.finite_univ (α := P)) Set.univ_nonempty
    exact ⟨m, fun b hb => hm (Set.mem_univ b) hb⟩
  · intro P _ S
    exact ⟨fun a => le_rfl, fun a b h1 h2 => Subtype.ext (le_antisymm h1 h2),
      fun a b c h1 h2 => le_trans h1 h2⟩
  · rintro P _ _ ⟨m, hm, huniq⟩
    refine ⟨m, fun x => ?_⟩
    obtain ⟨y, hyx, hy⟩ := Set.Finite.exists_le_minimal (Set.finite_univ (α := P))
      (Set.mem_univ x)
    have hymin : IsMin y := fun b hb => hy.2 (Set.mem_univ b) hb
    rw [huniq y hymin] at hyx
    exact hyx

/-! ## Maximal and minimal subgroups -/

lemma coatom_transport {G : Type*} [Group G] [DecidableEq G] [Fintype G] (H : Subgroup G) :
    IsCoatom H ↔ ((tEquiv G).symm H).1 ≠ Finset.univ ∧
      ∀ t : T G, ((tEquiv G).symm H).1 ⊂ t.1 → t.1 = Finset.univ := by
  have htop : ∀ t : T G, t.1 = Finset.univ ↔ tEquiv G t = ⊤ := by
    intro t
    rw [Subgroup.eq_top_iff', Finset.eq_univ_iff_forall]
    rfl
  obtain ⟨s, rfl⟩ := (tEquiv G).surjective H
  rw [OrderIso.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((htop s).1 h), fun t ht => (htop t).2 (h2 _ ?_)⟩
    exact (tEquiv G).strictMono (show s < t from ht)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((htop s).2 h), fun K hK => ?_⟩
    obtain ⟨t, rfl⟩ := (tEquiv G).surjective K
    exact (htop t).1 (h2 t ((tEquiv G).lt_iff_lt.1 hK))

lemma coe_eq_tEquiv {G : Type*} [Group G] [DecidableEq G] [Fintype G] (H : Subgroup G)
    (A : Finset G) : (H : Set G) = A ↔ ((tEquiv G).symm H).1 = A := by
  obtain ⟨s, rfl⟩ := (tEquiv G).surjective H
  rw [OrderIso.symm_apply_apply]
  exact ⟨fun h => Finset.coe_injective h, fun h => by rw [← h]; rfl⟩

open DihedralGroup in
lemma d4_coatoms : ∀ s : T (DihedralGroup 4),
    (s.1 ≠ Finset.univ ∧ ∀ t : T (DihedralGroup 4), s.1 ⊂ t.1 → t.1 = Finset.univ) ↔
      s.1 = {r 0, r 1, r 2, r 3} ∨ s.1 = {r 0, r 2, sr 0, sr 2} ∨
      s.1 = {r 0, r 2, sr 1, sr 3} := by
  set_option synthInstance.maxSize 2000 in
  set_option maxRecDepth 20000 in
  decide +kernel

open QuaternionGroup in
lemma q8_coatoms : ∀ s : T (QuaternionGroup 2),
    (s.1 ≠ Finset.univ ∧ ∀ t : T (QuaternionGroup 2), s.1 ⊂ t.1 → t.1 = Finset.univ) ↔
      s.1 = {a 0, a 1, a 2, a 3} ∨ s.1 = {a 0, a 2, xa 0, xa 2} ∨
      s.1 = {a 0, a 2, xa 1, xa 3} := by
  set_option synthInstance.maxSize 2000 in
  set_option maxRecDepth 20000 in
  decide +kernel

lemma atom_iff_two {G : Type*} [Group G] [Finite G] (h8 : Nat.card G = 2 ^ 3) (H : Subgroup G) :
    IsAtom H ↔ ∃ g : G, orderOf g = 2 ∧ H = Subgroup.zpowers g := by
  rw [atom_iff_prime]
  constructor
  · intro hp
    have hd : Nat.card H ∣ 2 ^ 3 := h8 ▸ Subgroup.card_subgroup_dvd_card H
    have h2 : Nat.card H = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)
    exact zpowers_of_card_prime H Nat.prime_two h2
  · rintro ⟨g, hg, rfl⟩
    rw [Nat.card_zpowers, hg]; exact Nat.prime_two

lemma no_greatest {G : Type*} [Group G] {A B : Subgroup G} (hA : IsCoatom A) (hB : IsCoatom B)
    (hne : A ≠ B) : ¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M := by
  rintro ⟨M, hM, h⟩
  have e : ∀ C : Subgroup G, IsCoatom C → C = M := fun C hC => by
    rcases hC.le_iff.1 (h C hC.1) with h1 | h1
    · exact absurd h1 hM
    · exact h1.symm
  exact hne ((e A hA).trans (e B hB).symm)

lemma no_least {G : Type*} [Group G] {A B : Subgroup G} (hA : IsAtom A) (hB : IsAtom B)
    (hne : A ≠ B) : ¬ ∃ M : Subgroup G, M ≠ ⊥ ∧ ∀ H : Subgroup G, H ≠ ⊥ → M ≤ H := by
  rintro ⟨M, hM, h⟩
  have e : ∀ C : Subgroup G, IsAtom C → M = C := fun C hC => by
    rcases hC.le_iff.1 (h C hC.1) with h1 | h1
    · exact absurd h1 hM
    · exact h1
  exact hne ((e A hA).symm.trans (e B hB))

section CyclicPart

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

lemma eq_range_pow (H : Subgroup G) :
    letI := IsCyclic.commGroup (α := G)
    H = (powMonoidHom H.index : G →* G).range := by
  let := IsCyclic.commGroup (α := G)
  have hle : (powMonoidHom H.index : G →* G).range ≤ H := by
    rintro _ ⟨x, rfl⟩
    exact H.pow_index_mem x
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right H.index_dvd_card,
    ← H.card_mul_index, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]

lemma cyc_le_iff (H K : Subgroup G) : H ≤ K ↔ K.index ∣ H.index := by
  let := IsCyclic.commGroup (α := G)
  refine ⟨Subgroup.index_dvd_of_le, fun ⟨c, hc⟩ => ?_⟩
  rw [eq_range_pow H, eq_range_pow K]
  rintro _ ⟨x, rfl⟩
  refine ⟨x ^ c, ?_⟩
  simp only [powMonoidHom_apply]
  rw [← pow_mul, mul_comm, ← hc]

omit [IsCyclic G] in
lemma index_zpowers_pow {a : G} (ha : Subgroup.zpowers a = ⊤) {d : ℕ} (hd : d ∣ Nat.card G) :
    (Subgroup.zpowers (a ^ d)).index = d := by
  have hoa : orderOf a = Nat.card G := by rw [← Nat.card_zpowers, ha, Subgroup.card_top]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact Nat.card_pos.ne' (zero_dvd_iff.1 hd)
  have h1 : Nat.card (Subgroup.zpowers (a ^ d)) = Nat.card G / d := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hd0 (hoa ▸ hd), hoa]
  have h2 := (Subgroup.zpowers (a ^ d)).card_mul_index
  rw [h1] at h2
  have h3 : Nat.card G / d * d = Nat.card G := Nat.div_mul_cancel hd
  have h4 : 0 < Nat.card G / d :=
    Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) (Nat.pos_of_ne_zero hd0)
  exact Nat.eq_of_mul_eq_mul_left h4 (h2.trans h3.symm)

lemma cyc_eq_iff (H K : Subgroup G) : H = K ↔ H.index = K.index :=
  ⟨fun h => h ▸ rfl, fun h => le_antisymm ((cyc_le_iff _ _).2 (by rw [h]))
    ((cyc_le_iff _ _).2 (by rw [h]))⟩

lemma cyc_coatom (H : Subgroup G) : IsCoatom H ↔ H.index.Prime := by
  obtain ⟨a, ha'⟩ := IsCyclic.exists_generator (α := G)
  have ha : Subgroup.zpowers a = ⊤ := (Subgroup.eq_top_iff' _).2 ha'
  constructor
  · intro h
    have h1 : H.index ≠ 1 := fun e => h.1 (Subgroup.index_eq_one.1 e)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hpn : p ∣ Nat.card G := hd.trans H.index_dvd_card
    have hi := index_zpowers_pow ha hpn
    have hle : H ≤ Subgroup.zpowers (a ^ p) := (cyc_le_iff _ _).2 (by rwa [hi])
    rcases h.le_iff.1 hle with ht | he
    · rw [ht, Subgroup.index_top] at hi; exact absurd hi.symm hp.ne_one
    · rw [← he, hi]; exact hp
  · intro hp
    refine ⟨fun e => ?_, fun K hK => ?_⟩
    · rw [e, Subgroup.index_top] at hp; exact Nat.not_prime_one hp
    · rcases (Nat.dvd_prime hp).1 (Subgroup.index_dvd_of_le hK.le) with h1 | h1
      · exact Subgroup.index_eq_one.1 h1
      · exact absurd ((cyc_eq_iff _ _).2 h1.symm) hK.ne

end CyclicPart

lemma cyclic_part (G : Type u) [Group G] [Finite G] (a : G) (ha : Subgroup.zpowers a = ⊤)
    (n : ℕ) (hn : Nat.card G = n) (h2 : 2 ≤ n) :
    (∀ H : Subgroup G, IsCoatom H ↔ ∃ p, p.Prime ∧ p ∣ n ∧ H = Subgroup.zpowers (a ^ p)) ∧
    (∀ p, p.Prime → p ∣ n → (Subgroup.zpowers (a ^ p)).index = p) ∧
    (∀ H : Subgroup G, IsAtom H ↔ ∃ p, p.Prime ∧ p ∣ n ∧ H = Subgroup.zpowers (a ^ (n / p))) ∧
    (∀ p, p.Prime → p ∣ n → Nat.card (Subgroup.zpowers (a ^ (n / p))) = p) ∧
    ((∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M) ↔ IsPrimePow n) ∧
    ((∃ M : Subgroup G, M ≠ ⊥ ∧ ∀ H : Subgroup G, H ≠ ⊥ → M ≤ H) ↔ IsPrimePow n) := by
  have : IsCyclic G := ⟨a, fun x => by
    have : x ∈ Subgroup.zpowers a := ha ▸ Subgroup.mem_top x
    exact this⟩
  subst hn
  have hidx : ∀ p, p ∣ Nat.card G → (Subgroup.zpowers (a ^ p)).index = p :=
    fun p hp => index_zpowers_pow ha hp
  have hcard : ∀ p, p.Prime → p ∣ Nat.card G →
      Nat.card (Subgroup.zpowers (a ^ (Nat.card G / p))) = p := by
    intro p hp hd
    have h1 := (Subgroup.zpowers (a ^ (Nat.card G / p))).card_mul_index
    rw [hidx _ (Nat.div_dvd_of_dvd hd)] at h1
    have h3 : p * (Nat.card G / p) = Nat.card G := Nat.mul_div_cancel' hd
    have h4 : 0 < Nat.card G / p := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) hp.pos
    exact Nat.eq_of_mul_eq_mul_right h4 (h1.trans h3.symm)
  have huniq : ∀ (H K : Subgroup G), Nat.card H = Nat.card K → H = K := by
    intro H K h
    refine (cyc_eq_iff _ _).2 (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) ?_)
    rw [H.card_mul_index, h, K.card_mul_index]
  have hco : ∀ H : Subgroup G, IsCoatom H ↔
      ∃ p, p.Prime ∧ p ∣ Nat.card G ∧ H = Subgroup.zpowers (a ^ p) := by
    intro H
    rw [cyc_coatom]
    constructor
    · intro h
      exact ⟨H.index, h, H.index_dvd_card, (cyc_eq_iff _ _).2 (hidx _ H.index_dvd_card).symm⟩
    · rintro ⟨p, hp, hd, rfl⟩
      rwa [hidx p hd]
  have hat : ∀ H : Subgroup G, IsAtom H ↔
      ∃ p, p.Prime ∧ p ∣ Nat.card G ∧ H = Subgroup.zpowers (a ^ (Nat.card G / p)) := by
    intro H
    rw [atom_iff_prime]
    constructor
    · intro h
      have hd := Subgroup.card_subgroup_dvd_card H
      exact ⟨_, h, hd, huniq _ _ (hcard _ h hd).symm⟩
    · rintro ⟨p, hp, hd, rfl⟩
      rwa [hcard p hp hd]
  have two : ¬ IsPrimePow (Nat.card G) → ∃ p q, p.Prime ∧ q.Prime ∧ p ∣ Nat.card G ∧
      q ∣ Nat.card G ∧ p ≠ q := by
    intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.card G ≠ 1 by omega)
    refine ⟨p, ?_⟩
    by_contra hc
    push Not at hc
    apply h
    rw [isPrimePow_iff_unique_prime_dvd]
    refine ⟨p, ⟨hp, hd⟩, fun q hq => ?_⟩
    by_contra hne
    exact hne (hc q hp hq.1 hd hq.2).symm
  refine ⟨hco, fun p _ hd => hidx p hd, hat, hcard, ?_, ?_⟩
  · constructor
    · intro hM
      by_contra h
      obtain ⟨p, q, hp, hq, hpd, hqd, hne⟩ := two h
      refine no_greatest ((hco _).2 ⟨p, hp, hpd, rfl⟩) ((hco _).2 ⟨q, hq, hqd, rfl⟩) (fun e => ?_) hM
      have := congrArg Subgroup.index e
      rw [hidx p hpd, hidx q hqd] at this
      exact hne this
    · intro h
      obtain ⟨p, k, hp, hk, hpk⟩ := h
      have hp' := Nat.prime_iff.2 hp
      have hpd : p ∣ Nat.card G := hpk ▸ dvd_pow_self p hk.ne'
      refine ⟨Subgroup.zpowers (a ^ p), ((hco _).2 ⟨p, hp', hpd, rfl⟩).1, fun H hH => ?_⟩
      rw [cyc_le_iff, hidx p hpd]
      have h1 : H.index ≠ 1 := fun e => hH (Subgroup.index_eq_one.1 e)
      have h3 : H.index ∣ p ^ k := hpk ▸ H.index_dvd_card
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp').1 h3
      rw [hj]
      refine dvd_pow_self p (fun h0 => h1 ?_)
      rw [hj, h0, pow_zero]
  · constructor
    · intro hM
      by_contra h
      obtain ⟨p, q, hp, hq, hpd, hqd, hne⟩ := two h
      refine no_least ((hat _).2 ⟨p, hp, hpd, rfl⟩) ((hat _).2 ⟨q, hq, hqd, rfl⟩) (fun e => ?_) hM
      have := congrArg (fun H : Subgroup G => Nat.card H) e
      simp only [hcard p hp hpd, hcard q hq hqd] at this
      exact hne this
    · intro h
      obtain ⟨p, k, hp, hk, hpk⟩ := h
      have hp' := Nat.prime_iff.2 hp
      have hpd : p ∣ Nat.card G := hpk ▸ dvd_pow_self p hk.ne'
      refine ⟨Subgroup.zpowers (a ^ (Nat.card G / p)), ((hat _).2 ⟨p, hp', hpd, rfl⟩).1,
        fun H hH => ?_⟩
      have h1 : Nat.card H ≠ 1 := fun e => hH (Subgroup.card_eq_one.1 e)
      have h3 : Nat.card H ∣ p ^ k := hpk ▸ Subgroup.card_subgroup_dvd_card H
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp').1 h3
      have h4 : p ∣ Nat.card H := by
        rw [hj]
        refine dvd_pow_self p (fun h0 => h1 ?_)
        rw [hj, h0, pow_zero]
      have : Fact p.Prime := ⟨hp'⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p h4
      have hx' : orderOf (x : G) = p := by rw [Subgroup.orderOf_coe]; exact hx
      have : Subgroup.zpowers (a ^ (Nat.card G / p)) = Subgroup.zpowers (x : G) :=
        huniq _ _ (by rw [hcard p hp' hpd, Nat.card_zpowers, hx'])
      rw [this]
      exact Subgroup.zpowers_le.2 x.2

open DihedralGroup in
lemma d4_part :
    (∀ H : Subgroup (DihedralGroup 4), IsCoatom H ↔
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 1, r 2, r 3} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 1, sr 3} : Finset (DihedralGroup 4))) ∧
    (∀ H : Subgroup (DihedralGroup 4), IsAtom H ↔
      ∃ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)), H = Subgroup.zpowers g) ∧
    (({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)).image
      (fun g => ({1, g} : Finset (DihedralGroup 4)))).card = 5 ∧
    (∀ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)),
      (Subgroup.zpowers g : Set (DihedralGroup 4)) = {1, g}) ∧
    (¬ ∃ M : Subgroup (DihedralGroup 4), M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M) ∧
    (¬ ∃ M : Subgroup (DihedralGroup 4), M ≠ ⊥ ∧ ∀ H, H ≠ ⊥ → M ≤ H) := by
  have h8 : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; norm_num
  have ho : ∀ g : DihedralGroup 4, orderOf g = 2 ↔
      g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)) := by
    intro g
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have hco : ∀ H : Subgroup (DihedralGroup 4), IsCoatom H ↔
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 1, r 2, r 3} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 1, sr 3} : Finset (DihedralGroup 4)) := by
    intro H
    rw [coatom_transport, coe_eq_tEquiv, coe_eq_tEquiv, coe_eq_tEquiv]
    exact d4_coatoms _
  have hat : ∀ H : Subgroup (DihedralGroup 4), IsAtom H ↔
      ∃ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)),
        H = Subgroup.zpowers g := by
    intro H
    rw [atom_iff_two h8]
    exact exists_congr fun g => and_congr_left' (ho g)
  have hz : ∀ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)),
      (Subgroup.zpowers g : Set (DihedralGroup 4)) = {1, g} := by
    intro g hg
    have hg2 := (ho g).2 hg
    have h1 : g ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hg2
      omega
    have h2 : ∀ x ∈ ({1, g} : Set (DihedralGroup 4)), x ∈ Subgroup.zpowers g := by
      rintro x (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    refine (Set.eq_of_subset_of_ncard_le h2 ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair h1.symm, ← Nat.card_coe_set_eq]
    exact le_of_eq (by rw [SetLike.coe_sort_coe, Nat.card_zpowers, hg2])
  refine ⟨hco, hat, by decide, hz, ?_, ?_⟩
  · have c1 : ∃ H : Subgroup (DihedralGroup 4),
        (H : Set (DihedralGroup 4)) = ↑({r 0, r 1, r 2, r 3} : Finset (DihedralGroup 4)) :=
      ⟨tEquiv _ ⟨{r 0, r 1, r 2, r 3}, by decide⟩, rfl⟩
    have c2 : ∃ H : Subgroup (DihedralGroup 4),
        (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) :=
      ⟨tEquiv _ ⟨{r 0, r 2, sr 0, sr 2}, by decide⟩, rfl⟩
    obtain ⟨A, hA⟩ := c1
    obtain ⟨B, hB⟩ := c2
    refine no_greatest ((hco A).2 (Or.inl hA)) ((hco B).2 (Or.inr (Or.inl hB))) (fun e => ?_)
    rw [e, hB, Finset.coe_inj] at hA
    revert hA; decide
  · refine no_least ((hat _).2 ⟨sr 0, by decide, rfl⟩) ((hat _).2 ⟨sr 1, by decide, rfl⟩)
      (fun e => ?_)
    have h1 := hz (sr 0) (by decide)
    have h2 := hz (sr 1) (by decide)
    rw [e, h2] at h1
    have : (sr 1 : DihedralGroup 4) ∈ ({1, sr 0} : Set (DihedralGroup 4)) := h1 ▸ Or.inr rfl
    rcases this with h | h
    · revert h; decide
    · rw [Set.mem_singleton_iff] at h; revert h; decide

open QuaternionGroup in
lemma q8_part :
    (∀ H : Subgroup (QuaternionGroup 2), IsCoatom H ↔
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 1, a 2, a 3} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 0, xa 2} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 1, xa 3} : Finset (QuaternionGroup 2))) ∧
    (∀ H : Subgroup (QuaternionGroup 2), IsAtom H ↔ H = Subgroup.zpowers (a 2)) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → Subgroup.zpowers (a 2) ≤ H) ∧
    (¬ ∃ M : Subgroup (QuaternionGroup 2), M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M) := by
  have h8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num
  have ho : ∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g = a 2 := by
    intro g
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have hco : ∀ H : Subgroup (QuaternionGroup 2), IsCoatom H ↔
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 1, a 2, a 3} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 0, xa 2} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 1, xa 3} : Finset (QuaternionGroup 2)) := by
    intro H
    rw [coatom_transport, coe_eq_tEquiv, coe_eq_tEquiv, coe_eq_tEquiv]
    exact q8_coatoms _
  have hat : ∀ H : Subgroup (QuaternionGroup 2), IsAtom H ↔ H = Subgroup.zpowers (a 2) := by
    intro H
    rw [atom_iff_two h8]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [(ho g).1 hg]
    · rintro rfl
      exact ⟨a 2, (ho _).2 rfl, rfl⟩
  have hleast : ∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → Subgroup.zpowers (a 2) ≤ H := by
    intro H hH
    rcases eq_bot_or_exists_atom_le H with h | ⟨A, hA, hle⟩
    · exact absurd h hH
    · rw [(hat A).1 hA] at hle; exact hle
  refine ⟨hco, hat, hleast, ?_⟩
  have c1 : ∃ H : Subgroup (QuaternionGroup 2),
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 1, a 2, a 3} : Finset (QuaternionGroup 2)) :=
    ⟨tEquiv _ ⟨{a 0, a 1, a 2, a 3}, by decide⟩, rfl⟩
  have c2 : ∃ H : Subgroup (QuaternionGroup 2),
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 0, xa 2} : Finset (QuaternionGroup 2)) :=
    ⟨tEquiv _ ⟨{a 0, a 2, xa 0, xa 2}, by decide⟩, rfl⟩
  obtain ⟨A, hA⟩ := c1
  obtain ⟨B, hB⟩ := c2
  refine no_greatest ((hco A).2 (Or.inl hA)) ((hco B).2 (Or.inr (Or.inl hB))) (fun e => ?_)
  rw [e, hB, Finset.coe_inj] at hA
  revert hA; decide

abbrev A4 := alternatingGroup (Fin 4)

def V4A : Subgroup A4 where
  carrier := {x | x ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have h : ∀ x y : A4, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by decide
    exact h x y hx hy
  inv_mem' {x} hx := by
    show x⁻¹ ^ 2 = 1
    rw [inv_pow, show x ^ 2 = 1 from hx, inv_one]

lemma a4_part :
    Nat.card V4A = 4 ∧
    (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
    (∀ H : Subgroup A4, IsCoatom H ↔ H = V4A ∨ Nat.card H = 3) ∧
    (∀ H : Subgroup A4, IsAtom H ↔ Nat.card H = 2 ∨ Nat.card H = 3) ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 2} = 3 ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4 ∧
    (¬ ∃ M : Subgroup A4, M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M) ∧
    (¬ ∃ M : Subgroup A4, M ≠ ⊥ ∧ ∀ H, H ≠ ⊥ → M ≤ H) := by
  have h12 : Nat.card A4 = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hV : Nat.card V4A = 4 := by
    have : Nat.card V4A = Nat.card {x : A4 // x ^ 2 = 1} := Nat.card_congr (Equiv.refl _)
    rw [this, Nat.card_eq_fintype_card]; decide
  have o2 : Nat.card {g : A4 // orderOf g = 2} = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : A4 => orderOf_eq_prime_iff (p := 2) (x := g))),
      Nat.card_eq_fintype_card]
    decide
  have o3 : Nat.card {g : A4 // orderOf g = 3} = 8 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : A4 => orderOf_eq_prime_iff (p := 3) (x := g))),
      Nat.card_eq_fintype_card]
    decide
  have c2 : Nat.card {H : Subgroup A4 // Nat.card H = 2} = 3 := by
    have := card_subgroups_mul (G := A4) Nat.prime_two
    rw [o2] at this; omega
  have c3 : Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4 := by
    have := card_subgroups_mul (G := A4) Nat.prime_three
    rw [o3] at this; omega
  have h6 : ∀ H : Subgroup A4, Nat.card H ≠ 6 := by
    intro H h
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [h, h12] at this; omega
    have hsq : ∀ g : A4, orderOf g = 3 → g ∈ H := by
      intro g hg
      have h1 : g ^ 3 = 1 := hg ▸ pow_orderOf_eq_one g
      have h2 : g = (g ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, h1, one_mul, pow_one]
      rw [h2]
      exact Subgroup.sq_mem_of_index_two hi _
    have : Nat.card {g : A4 // orderOf g = 3} ≤ Nat.card H :=
      Nat.card_le_card_of_injective (fun g => (⟨g.1, hsq _ g.2⟩ : H))
        (fun a b hab => Subtype.ext (by simpa using hab))
    omega
  have hdiv : ∀ H : Subgroup A4, Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨
      Nat.card H = 4 ∨ Nat.card H = 12 := by
    intro H
    have hd : Nat.card H ∣ 12 := h12 ▸ Subgroup.card_subgroup_dvd_card H
    have hm : Nat.card H ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    have h6' := h6 H
    rw [show Nat.divisors 12 = {1,2,3,4,6,12} by decide] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have htop : ∀ H : Subgroup A4, Nat.card H = 12 → H = ⊤ :=
    fun H h => Subgroup.eq_top_of_card_eq H (h.trans h12.symm)
  have hne : ∀ H : Subgroup A4, Nat.card H ≠ 12 → H ≠ ⊤ := by
    intro H h e
    rw [e, Subgroup.card_top, h12] at h
    exact h rfl
  have c3max : ∀ H : Subgroup A4, Nat.card H = 3 → IsCoatom H := by
    intro H h
    refine ⟨hne H (by omega), fun K hK => ?_⟩
    have h1 := Subgroup.card_dvd_of_le hK.le
    rcases hdiv K with k | k | k | k | k
    · rw [h, k] at h1; omega
    · rw [h, k] at h1; omega
    · exact absurd (Subgroup.eq_of_le_of_card_ge hK.le (by omega)) hK.ne
    · rw [h, k] at h1; omega
    · exact htop K k
  have Vmax : IsCoatom V4A := by
    refine ⟨hne _ (by omega), fun K hK => ?_⟩
    have h1 := Subgroup.card_dvd_of_le hK.le
    rcases hdiv K with k | k | k | k | k
    · rw [hV, k] at h1; omega
    · rw [hV, k] at h1; omega
    · rw [hV, k] at h1; omega
    · exact absurd (Subgroup.eq_of_le_of_card_ge hK.le (by omega)) hK.ne
    · exact htop K k
  have hco : ∀ H : Subgroup A4, IsCoatom H ↔ H = V4A ∨ Nat.card H = 3 := by
    intro H
    constructor
    · intro hH
      have le4 : ∀ K : Subgroup A4, (Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 4) →
          K ≤ V4A := by
        intro K hK x hx
        have h1 : orderOf x ∣ 4 := by
          have h2 := orderOf_dvd_natCard (⟨x, hx⟩ : K)
          rw [Subgroup.orderOf_mk] at h2
          rcases hK with k | k | k <;> rw [k] at h2
          · exact h2.trans (by norm_num)
          · exact h2.trans (by norm_num)
          · exact h2
        have h3 : ∀ y : A4, y ^ 4 = 1 → y ^ 2 = 1 := by decide
        exact h3 x (orderOf_dvd_iff_pow_eq_one.1 h1)
      have small : (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4) → H = V4A := by
        intro k
        rcases hH.le_iff.1 (le4 H k) with h | h
        · exact absurd h Vmax.1
        · exact h.symm
      rcases hdiv H with k | k | k | k | k
      · exact Or.inl (small (Or.inl k))
      · exact Or.inl (small (Or.inr (Or.inl k)))
      · exact Or.inr k
      · exact Or.inl (small (Or.inr (Or.inr k)))
      · exact absurd (htop H k) hH.1
    · rintro (rfl | h)
      · exact Vmax
      · exact c3max H h
  have hat : ∀ H : Subgroup A4, IsAtom H ↔ Nat.card H = 2 ∨ Nat.card H = 3 := by
    intro H
    rw [atom_iff_prime]
    constructor
    · intro hp
      rcases hdiv H with k | k | k | k | k
      · rw [k] at hp; exact absurd hp (by norm_num)
      · exact Or.inl k
      · exact Or.inr k
      · rw [k] at hp; exact absurd hp (by norm_num)
      · rw [k] at hp; exact absurd hp (by norm_num)
    · rintro (k | k) <;> rw [k]
      · exact Nat.prime_two
      · exact Nat.prime_three
  have two3 : ∃ A B : Subgroup A4, Nat.card A = 3 ∧ Nat.card B = 3 ∧ A ≠ B := by
    have : 1 < Nat.card {H : Subgroup A4 // Nat.card H = 3} := by omega
    have := (Finite.one_lt_card_iff_nontrivial).1 this
    obtain ⟨A, B, h⟩ := exists_pair_ne {H : Subgroup A4 // Nat.card H = 3}
    exact ⟨A.1, B.1, A.2, B.2, fun e => h (Subtype.ext e)⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := two3
  exact ⟨hV, h6, hco, hat, c2, c3,
    no_greatest (c3max A hA) (c3max B hB) hAB,
    no_least ((hat A).2 (Or.inr hA)) ((hat B).2 (Or.inr hB)) hAB⟩

open DihedralGroup QuaternionGroup in
/-- x.grp.order.poset.03.solution -/
theorem poset03 :
    (∀ (G : Type u) [Group G] [Finite G] (a : G), Subgroup.zpowers a = ⊤ →
      ∀ n : ℕ, Nat.card G = n → 2 ≤ n →
      (∀ H : Subgroup G, IsCoatom H ↔ ∃ p, p.Prime ∧ p ∣ n ∧ H = Subgroup.zpowers (a ^ p)) ∧
      (∀ p, p.Prime → p ∣ n → (Subgroup.zpowers (a ^ p)).index = p) ∧
      (∀ H : Subgroup G, IsAtom H ↔ ∃ p, p.Prime ∧ p ∣ n ∧ H = Subgroup.zpowers (a ^ (n / p))) ∧
      (∀ p, p.Prime → p ∣ n → Nat.card (Subgroup.zpowers (a ^ (n / p))) = p) ∧
      ((∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M) ↔ IsPrimePow n) ∧
      ((∃ M : Subgroup G, M ≠ ⊥ ∧ ∀ H : Subgroup G, H ≠ ⊥ → M ≤ H) ↔ IsPrimePow n)) ∧
    ((∀ H : Subgroup (DihedralGroup 4), IsCoatom H ↔
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 1, r 2, r 3} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) ∨
      (H : Set (DihedralGroup 4)) = ↑({r 0, r 2, sr 1, sr 3} : Finset (DihedralGroup 4))) ∧
    (∀ H : Subgroup (DihedralGroup 4), IsAtom H ↔
      ∃ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)), H = Subgroup.zpowers g) ∧
    (({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)).image
      (fun g => ({1, g} : Finset (DihedralGroup 4)))).card = 5 ∧
    (∀ g ∈ ({r 2, sr 0, sr 1, sr 2, sr 3} : Finset (DihedralGroup 4)),
      (Subgroup.zpowers g : Set (DihedralGroup 4)) = {1, g}) ∧
    (¬ ∃ M : Subgroup (DihedralGroup 4), M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M) ∧
    (¬ ∃ M : Subgroup (DihedralGroup 4), M ≠ ⊥ ∧ ∀ H, H ≠ ⊥ → M ≤ H)) ∧
    ((∀ H : Subgroup (QuaternionGroup 2), IsCoatom H ↔
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 1, a 2, a 3} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 0, xa 2} : Finset (QuaternionGroup 2)) ∨
      (H : Set (QuaternionGroup 2)) = ↑({a 0, a 2, xa 1, xa 3} : Finset (QuaternionGroup 2))) ∧
    (∀ H : Subgroup (QuaternionGroup 2), IsAtom H ↔ H = Subgroup.zpowers (a 2)) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → Subgroup.zpowers (a 2) ≤ H) ∧
    (¬ ∃ M : Subgroup (QuaternionGroup 2), M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M)) ∧
    (Nat.card V4A = 4 ∧
    (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
    (∀ H : Subgroup A4, IsCoatom H ↔ H = V4A ∨ Nat.card H = 3) ∧
    (∀ H : Subgroup A4, IsAtom H ↔ Nat.card H = 2 ∨ Nat.card H = 3) ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 2} = 3 ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4 ∧
    (¬ ∃ M : Subgroup A4, M ≠ ⊤ ∧ ∀ H, H ≠ ⊤ → H ≤ M) ∧
    (¬ ∃ M : Subgroup A4, M ≠ ⊥ ∧ ∀ H, H ≠ ⊥ → M ≤ H)) :=
  ⟨fun G _ _ a ha n hn h2 => cyclic_part G a ha n hn h2, d4_part, q8_part, a4_part⟩

/-! ## Automorphisms of subgroup posets -/

section Diamond

variable {L : Type*} [PartialOrder L] [BoundedOrder L]

lemma diamond_card [Finite L] (_hbt : (⊥ : L) ≠ ⊤)
    (h : ∀ x y : L, x ≠ ⊥ → y ≠ ⊤ → x ≤ y → x = y) :
    Nat.card (L ≃o L) = (Nat.card {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).factorial ∧
    (∀ a : L, a ≠ ⊥ → a ≠ ⊤ →
      Nat.card {f : L ≃o L // f a = a} =
        (Nat.card {x : L // x ≠ ⊥ ∧ x ≠ ⊤} - 1).factorial) := by
  classical
  have keep : ∀ (f : L ≃o L) (x : L), (x ≠ ⊥ ∧ x ≠ ⊤) ↔ (f x ≠ ⊥ ∧ f x ≠ ⊤) := by
    intro f x
    rw [Ne, Ne, Ne, Ne, ← f.map_bot, ← f.map_top, f.injective.eq_iff, f.injective.eq_iff,
      f.map_bot, f.map_top]
  let r : (L ≃o L) → Equiv.Perm {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := fun f => f.toEquiv.subtypeEquiv (keep f)
  -- extension of a permutation of the middle elements
  let g : Equiv.Perm {x : L // x ≠ ⊥ ∧ x ≠ ⊤} → Equiv.Perm L := fun σ => Equiv.Perm.ofSubtype σ
  have gmid : ∀ σ (x : L) (hx : x ≠ ⊥ ∧ x ≠ ⊤), g σ x = (σ ⟨x, hx⟩ : L) := fun σ x hx =>
    Equiv.Perm.ofSubtype_apply_of_mem σ hx
  have gout : ∀ σ (x : L), ¬ (x ≠ ⊥ ∧ x ≠ ⊤) → g σ x = x := fun σ x hx =>
    Equiv.Perm.ofSubtype_apply_of_not_mem σ hx
  have gbot : ∀ σ, g σ ⊥ = ⊥ := fun σ => gout σ _ (fun h => h.1 rfl)
  have gtop : ∀ σ, g σ ⊤ = ⊤ := fun σ => gout σ _ (fun h => h.2 rfl)
  have mono : ∀ σ (x y : L), x ≤ y → g σ x ≤ g σ y := by
    intro σ x y hxy
    by_cases hx : x = ⊥
    · rw [hx, gbot]; exact bot_le
    by_cases hy : y = ⊤
    · rw [hy, gtop]; exact le_top
    rw [h x y hx hy hxy]
  have ginv : ∀ σ x, g σ⁻¹ (g σ x) = x := by
    intro σ x
    show (Equiv.Perm.ofSubtype σ⁻¹) (Equiv.Perm.ofSubtype σ x) = x
    rw [map_inv]; simp
  let e : Equiv.Perm {x : L // x ≠ ⊥ ∧ x ≠ ⊤} → (L ≃o L) := fun σ =>
    { toEquiv := g σ
      map_rel_iff' := by
        intro x y
        refine ⟨fun hxy => ?_, mono σ x y⟩
        have := mono σ⁻¹ _ _ hxy
        rwa [ginv, ginv] at this }
  have er : ∀ f, e (r f) = f := by
    intro f
    apply DFunLike.ext
    intro x
    show g (r f) x = f x
    by_cases hx : x ≠ ⊥ ∧ x ≠ ⊤
    · rw [gmid _ x hx]; rfl
    · rw [gout _ x hx]
      rcases not_and_or.1 hx with h' | h'
      · rw [not_not.1 h', f.map_bot]
      · rw [not_not.1 h', f.map_top]
  have re : ∀ σ, r (e σ) = σ := by
    intro σ
    apply Equiv.ext
    intro x
    apply Subtype.ext
    show g σ x.1 = _
    rw [gmid σ x.1 x.2]
  let E : (L ≃o L) ≃ Equiv.Perm {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := ⟨r, e, er, re⟩
  refine ⟨by rw [Nat.card_congr E, Nat.card_perm], fun a ha ha' => ?_⟩
  let m : {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := ⟨a, ha, ha'⟩
  have E' : {f : L ≃o L // f a = a} ≃
      {σ : Equiv.Perm {x : L // x ≠ ⊥ ∧ x ≠ ⊤} // ∀ y, ¬ y ≠ m → σ y = y} := by
    refine E.subtypeEquiv (fun f => ?_)
    constructor
    · intro hf y hy
      rw [not_not.1 hy]
      exact Subtype.ext hf
    · intro hf
      exact congrArg Subtype.val (hf m (not_not.2 rfl))
  rw [Nat.card_congr (E'.trans (Equiv.Perm.subtypeEquivSubtypePerm (fun y => y ≠ m)).symm),
    Nat.card_perm]
  congr 1
  have := Fintype.ofFinite {x : L // x ≠ ⊥ ∧ x ≠ ⊤}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

end Diamond

/-- The homomorphism `α ↦ α_*`. -/
def star (G : Type*) [Group G] : MulAut G →* (Subgroup G ≃o Subgroup G) where
  toFun α := α.mapSubgroup
  map_one' := by
    apply DFunLike.ext
    intro H
    exact Subgroup.map_id H
  map_mul' α β := by
    apply DFunLike.ext
    intro H
    exact (Subgroup.map_map H α.toMonoidHom β.toMonoidHom).symm

lemma star_apply {G : Type*} [Group G] (α : MulAut G) (H : Subgroup G) :
    star G α H = H.map α.toMonoidHom := rfl

lemma card_map_aut {G : Type*} [Group G] (α : MulAut G) (H : Subgroup G) :
    Nat.card (star G α H) = Nat.card H :=
  (Nat.card_congr (α.subgroupMap H).toEquiv).symm

lemma card_middle {G : Type*} [Group G] [DecidableEq G] [Fintype G] :
    Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} =
      Nat.card {s : T G // s.1 ≠ {1} ∧ s.1 ≠ Finset.univ} := by
  refine (Nat.card_congr ((tEquiv G).toEquiv.subtypeEquiv (fun s => ?_))).symm
  have h1 : tEquiv G s = ⊥ ↔ s.1 = {1} := by
    rw [Subgroup.eq_bot_iff_forall]
    constructor
    · intro h
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨s.2.1, fun x hx => h x hx⟩
    · intro h x hx
      rw [mem_tEquiv, h, Finset.mem_singleton] at hx
      exact hx
  have h2 : tEquiv G s = ⊤ ↔ s.1 = Finset.univ := by
    rw [Subgroup.eq_top_iff', Finset.eq_univ_iff_forall]
    rfl
  exact and_congr (not_congr h1.symm) (not_congr h2.symm)

/-- If `α_*` is trivial then `α` fixes every element of order two. -/
lemma fix_of_star {G : Type*} [Group G] (α : MulAut G) (h : star G α = 1) (x : G)
    (hx : x ^ 2 = 1) : α x = x := by
  by_cases h1 : x = 1
  · rw [h1, map_one]
  have h2 : star G α (Subgroup.zpowers x) = Subgroup.zpowers x := by rw [h]; rfl
  have h3 : α x ∈ Subgroup.zpowers x := by
    have : α x ∈ star G α (Subgroup.zpowers x) :=
      Subgroup.mem_map_of_mem α.toMonoidHom (Subgroup.mem_zpowers x)
    rwa [h2] at this
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h3
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : α x = 1 := by
      rw [← hn, hk, ← two_mul, zpow_mul, show x ^ (2 : ℤ) = 1 by exact_mod_cast hx, one_zpow]
    exact absurd (α.injective (this.trans (map_one α).symm)) h1
  · rw [← hn, hk, zpow_add, zpow_mul, show x ^ (2 : ℤ) = 1 by exact_mod_cast hx, one_zpow,
      one_mul, zpow_one]

abbrev C6 := Multiplicative (ZMod 6)
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev S3 := Equiv.Perm (Fin 3)

set_option synthInstance.maxSize 4000 in
/-- x.grp.order.order-isomorphism.14.solution -/
theorem iso14 :
    (Nat.card (Subgroup C6 ≃o Subgroup C6) = 2 ∧ Nat.card (MulAut C6) = 2 ∧
      (star C6).ker = ⊤ ∧ (star C6).range = ⊥) ∧
    (Nat.card (Subgroup V4 ≃o Subgroup V4) = 6 ∧ (star V4).ker = ⊥ ∧
      Nat.card (star V4).range = 6 ∧ (star V4).range = ⊤) ∧
    (Nat.card (Subgroup S3 ≃o Subgroup S3) = 24 ∧ (star S3).ker = ⊥ ∧
      Nat.card (star S3).range = 6 ∧
      (∀ f : Subgroup S3 ≃o Subgroup S3,
        f ∈ (star S3).range ↔ f (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3))) := by
  have dia : ∀ (G : Type) [Group G] [DecidableEq G] [Fintype G],
      (∃ x : G, x ≠ 1) →
      (∀ s t : T G, s.1 ≠ {1} → t.1 ≠ Finset.univ → s.1 ⊆ t.1 → s = t) →
      (⊥ : Subgroup G) ≠ ⊤ ∧
      (∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊤ → H ≤ K → H = K) := by
    intro G _ _ _ ⟨x, hx⟩ h
    refine ⟨fun e => hx ?_, fun H K hH hK hle => ?_⟩
    · have : x ∈ (⊥ : Subgroup G) := e ▸ Subgroup.mem_top x
      exact Subgroup.mem_bot.1 this
    obtain ⟨s, rfl⟩ := (tEquiv G).surjective H
    obtain ⟨t, rfl⟩ := (tEquiv G).surjective K
    refine congrArg _ (h s t (fun e => hH ?_) (fun e => hK ?_) hle)
    · rw [Subgroup.eq_bot_iff_forall]
      intro y hy
      rw [mem_tEquiv, e, Finset.mem_singleton] at hy
      exact hy
    · rw [Subgroup.eq_top_iff']
      intro y
      rw [mem_tEquiv, e]; exact Finset.mem_univ _
  have fin : ∀ (G : Type) [Group G] [Finite G], Finite (Subgroup G ≃o Subgroup G) := by
    intro G _ _
    exact Finite.of_injective (fun f : Subgroup G ≃o Subgroup G => (f : Subgroup G → Subgroup G))
      DFunLike.coe_injective
  refine ⟨?_, ?_, ?_⟩
  · have d := dia C6 ⟨Multiplicative.ofAdd 1, by decide⟩ (by
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel)
    have m : Nat.card {H : Subgroup C6 // H ≠ ⊥ ∧ H ≠ ⊤} = 2 := by
      rw [card_middle, Nat.card_eq_fintype_card]
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel
    have c1 : Nat.card (Subgroup C6 ≃o Subgroup C6) = 2 := by
      rw [(diamond_card d.1 d.2).1, m]; rfl
    have c2 : Nat.card (MulAut C6) = 2 := by
      rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      decide
    have triv : ∀ α : MulAut C6, star C6 α = 1 := by
      intro α
      apply DFunLike.ext
      intro H
      show star C6 α H = H
      exact (cyc_eq_iff _ _).2 (by
        have h1 := (star C6 α H).card_mul_index
        rw [card_map_aut] at h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) (h1.trans H.card_mul_index.symm))
    refine ⟨c1, c2, ?_, ?_⟩
    · rw [eq_top_iff]; intro α _; exact triv α
    · rw [eq_bot_iff]
      rintro _ ⟨α, rfl⟩
      exact triv α
  · have := fin V4
    have d := dia V4 ⟨Multiplicative.ofAdd (1, 0), by decide⟩ (by
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel)
    have m : Nat.card {H : Subgroup V4 // H ≠ ⊥ ∧ H ≠ ⊤} = 3 := by
      rw [card_middle, Nat.card_eq_fintype_card]
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel
    have c1 : Nat.card (Subgroup V4 ≃o Subgroup V4) = 6 := by
      rw [(diamond_card d.1 d.2).1, m]; rfl
    have inj : Function.Injective (star V4) := by
      rw [injective_iff_map_eq_one]
      intro α h
      apply MulEquiv.ext
      intro x
      have h2 : ∀ x : V4, x ^ 2 = 1 := by decide
      exact fix_of_star α h x (h2 x)
    have c2 : Nat.card (MulAut V4) = 6 := by
      have E : MulAut V4 ≃ {f : Equiv.Perm V4 // ∀ a b, f (a * b) = f a * f b} :=
        { toFun := fun α => ⟨α.toEquiv, fun a b => map_mul α a b⟩
          invFun := fun f => ⟨f.1, f.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr E, Nat.card_eq_fintype_card]
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel
    have r : Nat.card (star V4).range = 6 := by
      rw [← c2]
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
    refine ⟨c1, (MonoidHom.ker_eq_bot_iff _).2 inj, r, ?_⟩
    exact Subgroup.eq_top_of_card_eq _ (r.trans c1.symm)
  · have := fin S3
    have d := dia S3 ⟨Equiv.swap 0 1, by decide⟩ (by
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel)
    have m : Nat.card {H : Subgroup S3 // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
      rw [card_middle, Nat.card_eq_fintype_card]
      set_option synthInstance.maxSize 2000 in
      set_option maxRecDepth 20000 in decide +kernel
    have c1 : Nat.card (Subgroup S3 ≃o Subgroup S3) = 24 := by
      rw [(diamond_card d.1 d.2).1, m]; rfl
    have gen : ∀ α β : MulAut S3, α (Equiv.swap 0 1) = β (Equiv.swap 0 1) →
        α (Equiv.swap 1 2) = β (Equiv.swap 1 2) → α = β := by
      intro α β h1 h2
      have : α.toMonoidHom = β.toMonoidHom := by
        refine MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ 2) ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact h1
        · exact h2
      exact MulEquiv.ext fun x => DFunLike.congr_fun this x
    have inj : Function.Injective (star S3) := by
      rw [injective_iff_map_eq_one]
      intro α h
      refine gen α 1 ?_ ?_
      · exact fix_of_star α h _ (by decide)
      · exact fix_of_star α h _ (by decide)
    have c2 : Nat.card (MulAut S3) = 6 := by
      apply le_antisymm
      · have key : ∀ α : MulAut S3, (α (Equiv.swap 0 1)) ^ 2 = 1 ∧ α (Equiv.swap 0 1) ≠ 1 ∧
            (α (Equiv.swap 1 2)) ^ 2 = 1 ∧ α (Equiv.swap 1 2) ≠ 1 ∧
            α (Equiv.swap 0 1) ≠ α (Equiv.swap 1 2) := by
          intro α
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [← map_pow, show (Equiv.swap 0 1 : S3) ^ 2 = 1 by decide, map_one]
          · rw [Ne, MulEquiv.map_eq_one_iff]; decide
          · rw [← map_pow, show (Equiv.swap 1 2 : S3) ^ 2 = 1 by decide, map_one]
          · rw [Ne, MulEquiv.map_eq_one_iff]; decide
          · exact fun h => absurd (α.injective h) (by decide)
        let F : MulAut S3 → {p : S3 × S3 // p.1 ^ 2 = 1 ∧ p.1 ≠ 1 ∧ p.2 ^ 2 = 1 ∧ p.2 ≠ 1 ∧
            p.1 ≠ p.2} := fun α => ⟨(α (Equiv.swap 0 1), α (Equiv.swap 1 2)), key α⟩
        have hF : Function.Injective F := fun α β h =>
          gen α β (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
        refine (Nat.card_le_card_of_injective F hF).trans (le_of_eq ?_)
        rw [Nat.card_eq_fintype_card]
        set_option synthInstance.maxSize 2000 in
        set_option maxRecDepth 20000 in decide +kernel
      · have hc : Function.Injective (MulAut.conj : S3 →* MulAut S3) := by
          rw [injective_iff_map_eq_one]
          intro g hg
          have h : ∀ x : S3, g * x * g⁻¹ = x := fun x => DFunLike.congr_fun hg x
          have key : ∀ g : S3, (∀ x : S3, g * x * g⁻¹ = x) → g = 1 := by decide
          exact key g h
        have : Finite (MulAut S3) := Finite.of_injective (fun α : MulAut S3 => (α : S3 → S3))
          DFunLike.coe_injective
        refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective _ hc)
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        rfl
    have r : Nat.card (star S3).range = 6 := by
      rw [← c2]
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
    have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have A1 : alternatingGroup (Fin 3) ≠ ⊥ := by
      intro e; rw [e, Subgroup.card_bot] at hA; omega
    have A2 : alternatingGroup (Fin 3) ≠ ⊤ := by
      intro e
      rw [e, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card] at hA
      simp [Nat.factorial] at hA
    have st : Nat.card {f : Subgroup S3 ≃o Subgroup S3 //
        f (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3)} = 6 := by
      rw [(diamond_card d.1 d.2).2 _ A1 A2, m]; rfl
    have sub : ∀ f ∈ (star S3).range, f (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3) := by
      rintro _ ⟨α, rfl⟩
      have hc := card_map_aut α (alternatingGroup (Fin 3))
      rw [hA] at hc
      have hi : (star S3 α (alternatingGroup (Fin 3))).index = 2 := by
        have := (star S3 α (alternatingGroup (Fin 3))).card_mul_index
        rw [hc, Nat.card_perm, Nat.card_eq_fintype_card] at this
        simp [Nat.factorial] at this
        omega
      exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi
    refine ⟨c1, (MonoidHom.ker_eq_bot_iff _).2 inj, r, fun f => ⟨sub f, fun hf => ?_⟩⟩
    let F : (star S3).range → {f : Subgroup S3 ≃o Subgroup S3 //
        f (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3)} :=
      fun x => ⟨x.1, sub x.1 x.2⟩
    have hF : Function.Injective F := fun a b h =>
      Subtype.ext (congrArg (fun z => z.1) h)
    have hb : Function.Bijective F :=
      (Nat.bijective_iff_injective_and_card F).2 ⟨hF, r.trans st.symm⟩
    obtain ⟨x, hx⟩ := hb.2 ⟨f, hf⟩
    have : x.1 = f := congrArg Subtype.val hx
    exact this ▸ x.2

/-- x.grp.order.order-isomorphism.15.solution -/
theorem iso15 :
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H) (A A' : Subgroup G),
      (A ⊔ A').map f = A.map f ⊔ A'.map f) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H) (B B' : Subgroup H),
      (B ⊓ B').comap f = B.comap f ⊓ B'.comap f) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (A A' : Subgroup G),
      (A ⊓ A').map f = A.map f ⊓ A'.map f) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (B B' : Subgroup H),
      (B ⊔ B').comap f = B.comap f ⊔ B'.comap f) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H), Function.Surjective f →
      ∀ B B' : Subgroup H, (B ⊔ B').comap f = B.comap f ⊔ B'.comap f) ∧
    -- the witnesses: `a, b` the generators of `V4`; the projection `V4 → V4/⟨ab⟩` for (c),
    -- the inclusion `⟨ab⟩ → V4` for (d)
    (let a : V4 := Multiplicative.ofAdd (1, 0)
     let b : V4 := Multiplicative.ofAdd (0, 1)
     let π := QuotientGroup.mk' (Subgroup.zpowers (a * b))
     let i := (Subgroup.zpowers (a * b)).subtype
     (Subgroup.zpowers a ⊓ Subgroup.zpowers b).map π ≠
        (Subgroup.zpowers a).map π ⊓ (Subgroup.zpowers b).map π ∧
     (Subgroup.zpowers a ⊔ Subgroup.zpowers b).comap i ≠
        (Subgroup.zpowers a).comap i ⊔ (Subgroup.zpowers b).comap i) := by
  let a : V4 := Multiplicative.ofAdd (1, 0)
  let b : V4 := Multiplicative.ofAdd (0, 1)
  let π := QuotientGroup.mk' (Subgroup.zpowers (a * b))
  let i := (Subgroup.zpowers (a * b)).subtype
  have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have mem : ∀ (x : V4), x ^ 2 = 1 → ∀ y ∈ Subgroup.zpowers x, y = 1 ∨ y = x := by
    intro x hx y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hx2 : x ^ (2 : ℤ) = 1 := by exact_mod_cast hx
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk, ← two_mul, zpow_mul, hx2, one_zpow]
    · right; rw [hk, zpow_add, zpow_mul, hx2, one_zpow, one_mul, zpow_one]
  have wc : (Subgroup.zpowers a ⊓ Subgroup.zpowers b).map π ≠
      (Subgroup.zpowers a).map π ⊓ (Subgroup.zpowers b).map π := by
    intro h1
    have h2 : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      rintro y ⟨hya, hyb⟩
      rcases mem a (by decide) y hya with h | h
      · exact h
      rcases mem b (by decide) y hyb with h' | h'
      · exact h'
      exact absurd (h.symm.trans h') (by decide)
    rw [h2, Subgroup.map_bot] at h1
    have hab : π a = π b := by
      refine QuotientGroup.eq.2 ?_
      rw [show a⁻¹ * b = a * b by decide]
      exact Subgroup.mem_zpowers _
    have h3 : π a ∈ (Subgroup.zpowers a).map π ⊓ (Subgroup.zpowers b).map π :=
      ⟨⟨a, Subgroup.mem_zpowers a, rfl⟩, ⟨b, Subgroup.mem_zpowers b, hab.symm⟩⟩
    rw [← h1, Subgroup.mem_bot] at h3
    have h4 : a ∈ Subgroup.zpowers (a * b) := (QuotientGroup.eq_one_iff a).1 h3
    rcases mem (a * b) (by decide) a h4 with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have wd : (Subgroup.zpowers a ⊔ Subgroup.zpowers b).comap i ≠
      (Subgroup.zpowers a).comap i ⊔ (Subgroup.zpowers b).comap i := by
    intro h1
    let c : V4 := a * b
    have triv : ∀ x : V4, x ^ 2 = 1 → x ≠ c → (Subgroup.zpowers x).comap i = ⊥ := by
      intro x hx hxc
      rw [Subgroup.eq_bot_iff_forall]
      intro y hy
      apply Subtype.ext
      rcases mem x hx y.1 hy with h | h
      · exact h
      rcases mem c (by decide) y.1 y.2 with h' | h'
      · exact h'
      exact absurd (h.symm.trans h') hxc
    rw [triv a (by decide) (by decide), triv b (by decide) (by decide), sup_idem] at h1
    have h2 : (⟨c, Subgroup.mem_zpowers c⟩ : Subgroup.zpowers c) ∈
        (Subgroup.zpowers a ⊔ Subgroup.zpowers b).comap i :=
      Subgroup.mul_mem_sup (Subgroup.mem_zpowers a) (Subgroup.mem_zpowers b)
    rw [h1, Subgroup.mem_bot] at h2
    exact absurd (congrArg Subtype.val h2) (show c ≠ 1 by decide)
  exact ⟨fun G H _ _ f A A' => Subgroup.map_sup A A' f,
    fun G H _ _ f B B' => Subgroup.comap_inf B B' f,
    fun h => wc (h V4 _ π _ _), fun h => wd (h _ V4 i _ _),
    fun G H _ _ f hf B B' => (Subgroup.comap_sup_eq f B B' hf).symm, wc, wd⟩

/-! ## Order embeddings -/

/-- The four element poset of the exercise: `a, b, c, d` are `0, 1, 2, 3`. -/
def P4le (x y : Fin 4) : Prop := x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3)

instance : DecidableRel P4le := fun x y => by unfold P4le; infer_instance

def down (x : Fin 4) : Finset (Fin 4) := Finset.univ.filter (fun y => P4le y x)

def S12 (d : ℕ) : Finset ℕ := ({2, 3, 4} : Finset ℕ).filter (· ∣ d)

def exps (p : Fin 3 × Fin 2) : Nat.divisors 12 :=
  ⟨2 ^ p.1.val * 3 ^ p.2.val, by revert p; decide⟩

lemma exps_bij : Function.Bijective exps := by decide

lemma exps_le : ∀ p q : Fin 3 × Fin 2, p ≤ q ↔ (exps p).1 ∣ (exps q).1 := by decide

/-- x.grp.order.order-isomorphism.16.solution -/
theorem iso16 :
    ((∀ x, P4le x x) ∧ (∀ x y, P4le x y → P4le y x → x = y) ∧
      (∀ x y z, P4le x y → P4le y z → P4le x z) ∧
      down 0 = {0} ∧ down 1 = {1} ∧ down 2 = {0, 1, 2} ∧ down 3 = {1, 3} ∧
      Function.Injective down ∧ (∀ x y, P4le x y ↔ down x ⊆ down y)) ∧
    (S12 1 = ∅ ∧ S12 2 = {2} ∧ S12 4 = {2, 4} ∧ S12 3 = {3} ∧ S12 6 = {2, 3} ∧
      S12 12 = {2, 3, 4} ∧ (∀ d ∈ Nat.divisors 12, S12 d ⊆ {2, 3, 4}) ∧
      (∀ d ∈ Nat.divisors 12, ∀ e ∈ Nat.divisors 12, (d ∣ e ↔ S12 d ⊆ S12 e))) ∧
    (∀ (X : Type u), Nat.card X = 2 →
      ¬ ∃ g : Nat.divisors 12 → Set X, ∀ d e : Nat.divisors 12, (d.1 ∣ e.1 ↔ g d ⊆ g e)) ∧
    (∃ φ : Fin 3 × Fin 2 ≃ Nat.divisors 12,
      (∀ p, (φ p).1 = 2 ^ p.1.val * 3 ^ p.2.val) ∧
      (∀ p q, p ≤ q ↔ (φ p).1 ∣ (φ q).1)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro X hX ⟨g, hg⟩
    have hinj : Function.Injective g := by
      intro d e h
      exact Subtype.ext (Nat.dvd_antisymm ((hg d e).2 h.subset) ((hg e d).2 h.symm.subset))
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have h1 := Nat.card_le_card_of_injective g hinj
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card (α := Set X), Fintype.card_set, ← Nat.card_eq_fintype_card, hX,
      Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    revert h1; decide
  · exact ⟨Equiv.ofBijective exps exps_bij, fun _ => rfl, exps_le⟩

/-! ## Groups whose subgroup poset has height two -/

/-- Non-trivial, and the subgroups strictly between `⊥` and `⊤` are pairwise incomparable. -/
def Flat (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊤ → H ≤ K → H = K

/-- The number of subgroups strictly between. -/
noncomputable def mid (G : Type*) [Group G] : ℕ := Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤}

section

variable {G : Type*} [Group G] [Finite G]

lemma flat_prime (h : Flat G) (H : Subgroup G) (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) :
    (Nat.card H).Prime := by
  have hc : Nat.card H ≠ 1 := fun e => h1 (Subgroup.card_eq_one.1 e)
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hc
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hd
  have hx' : orderOf (x : G) = r := by rw [Subgroup.orderOf_coe]; exact hx
  have hz : Subgroup.zpowers (x : G) ≠ ⊥ := by
    rw [Ne, Subgroup.zpowers_eq_bot]
    intro e
    rw [e, orderOf_one] at hx'
    exact hr.ne_one hx'.symm
  rw [← h.2 _ H hz h2 (Subgroup.zpowers_le.2 x.2), Nat.card_zpowers, hx']
  exact hr

lemma flat_of_prime [Nontrivial G]
    (h : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime) : Flat G := by
  refine ⟨inferInstance, fun H K h1 h2 hle => ?_⟩
  have hK : K ≠ ⊥ := fun e => h1 (le_bot_iff.1 (e ▸ hle))
  have hp := h K hK h2
  rcases (Nat.dvd_prime hp).1 (Subgroup.card_dvd_of_le hle) with e | e
  · exact absurd (Subgroup.card_eq_one.1 e) h1
  · exact Subgroup.eq_of_le_of_card_ge hle e.ge

lemma card_two_primes {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : m ∣ p * q) (h1 : m ≠ 1)
    (h2 : m ≠ p * q) : m = p ∨ m = q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 hm
  rcases (Nat.dvd_prime hp).1 ha with rfl | rfl <;> rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
  · exact absurd rfl h1
  · exact Or.inr (one_mul _)
  · exact Or.inl (mul_one _)
  · exact absurd rfl h2

lemma flat_of_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : Nat.card G = p * q) :
    Flat G ∧ ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p ∨ Nat.card H = q := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
    (hc ▸ one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le)
  have key : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p ∨ Nat.card H = q := by
    intro H h1 h2
    exact card_two_primes hp hq (hc ▸ Subgroup.card_subgroup_dvd_card H)
      (fun e => h1 (Subgroup.card_eq_one.1 e))
      (fun e => h2 (Subgroup.eq_top_of_card_eq H (e.trans hc.symm)))
  refine ⟨flat_of_prime (fun H h1 h2 => ?_), key⟩
  rcases key H h1 h2 with e | e <;> rw [e] <;> assumption

lemma flat_of_prime_card {p : ℕ} (hp : p.Prime) (hc : Nat.card G = p) : Flat G ∧ mid G = 0 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (hc ▸ hp.one_lt)
  have key : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → False := by
    intro H h1 h2
    rcases (Nat.dvd_prime hp).1 (hc ▸ Subgroup.card_subgroup_dvd_card H) with e | e
    · exact h1 (Subgroup.card_eq_one.1 e)
    · exact h2 (Subgroup.eq_top_of_card_eq H (e.trans hc.symm))
  refine ⟨flat_of_prime (fun H h1 h2 => (key H h1 h2).elim), ?_⟩
  have : IsEmpty {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} := ⟨fun H => key H.1 H.2.1 H.2.2⟩
  exact Nat.card_of_isEmpty

lemma flat_card (h : Flat G) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.card G = p ∨ Nat.card G = p ^ 2 ∨ (p ≠ q ∧ Nat.card G = p * q)) := by
  classical
  have := h.1
  have h1 : Nat.card G ≠ 1 := (Finite.one_lt_card_iff_nontrivial.2 h.1).ne'
  have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  by_cases two : ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ q ≠ p
  swap
  · push Not at two
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd h0 (p := p) (fun {d} hd hdd => two d hd hdd)
    set a := (Nat.card G).primeFactorsList.length with ha
    have ha0 : a ≠ 0 := fun e => h1 (by rw [hpow, e, pow_zero])
    have ha3 : ¬ 3 ≤ a := by
      intro h3
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
        (n := a - 1) (by rw [hpow]; exact pow_dvd_pow p (by omega))
      have k1 : K ≠ ⊥ := by
        intro e
        rw [e, Subgroup.card_bot] at hK
        exact (Nat.one_lt_pow (show a - 1 ≠ 0 by omega) hp.one_lt).ne hK
      have k2 : K ≠ ⊤ := by
        intro e
        rw [e, Subgroup.card_top, hpow] at hK
        have := Nat.pow_right_injective hp.two_le hK
        omega
      have := flat_prime h K k1 k2
      rw [hK] at this
      exact Nat.Prime.not_prime_pow (show 2 ≤ a - 1 by omega) this
    refine ⟨p, p, hp, hp, ?_⟩
    have : a = 1 ∨ a = 2 := by omega
    rcases this with e | e
    · left; rw [hpow, e, pow_one]
    · right; left; rw [hpow, e]
  · obtain ⟨q, hq, hqd, hne⟩ := two
    have sq : Squarefree (Nat.card G) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hrr
      have : Fact r.Prime := ⟨hr⟩
      have hrd : r ∣ Nat.card G := (dvd_mul_right r r).trans hrr
      obtain ⟨s, hs, hsd, hsr⟩ : ∃ s, s.Prime ∧ s ∣ Nat.card G ∧ s ≠ r := by
        by_cases e : r = p
        · exact ⟨q, hq, hqd, e ▸ hne⟩
        · exact ⟨p, hp, hpd, Ne.symm e⟩
      let P : Sylow r G := default
      have hP := P.card_eq_multiplicity
      have h2 : 2 ≤ (Nat.card G).factorization r :=
        (hr.pow_dvd_iff_le_factorization h0).1 (by rwa [pow_two])
      have k1 : (P : Subgroup G) ≠ ⊥ := by
        intro e
        rw [e, Subgroup.card_bot] at hP
        exact (Nat.one_lt_pow (by omega) hr.one_lt).ne hP
      have k2 : (P : Subgroup G) ≠ ⊤ := by
        intro e
        rw [e, Subgroup.card_top] at hP
        rw [hP] at hsd
        exact hsr ((Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow hsd))
      have := flat_prime h _ k1 k2
      rw [hP] at this
      exact Nat.Prime.not_prime_pow h2 this
    have : IsZGroup G := IsZGroup.of_squarefree sq
    have normal : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_cases hc : commutator G = ⊥
      · have comm : ∀ a b : G, a * b = b * a := by
          intro a b
          have : ⁅a, b⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hc, Subgroup.mem_bot] at this
          exact commutatorElement_eq_one_iff_mul_comm.1 this
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
        refine ⟨Subgroup.zpowers x, ⟨fun n hn g => ?_⟩, ?_, ?_⟩
        · rw [comm g n, mul_inv_cancel_right]; exact hn
        · rw [Ne, Subgroup.zpowers_eq_bot]
          intro e
          rw [e, orderOf_one] at hx
          exact hp.ne_one hx.symm
        · intro e
          have hcard : Nat.card G = p := by
            rw [← Subgroup.card_top (G := G), ← e, Nat.card_zpowers, hx]
          rw [hcard] at hqd
          exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqd)
      · exact ⟨commutator G, inferInstance, hc,
          (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne⟩
    obtain ⟨N, hN, n1, n2⟩ := normal
    have hr := flat_prime h N n1 n2
    set r := Nat.card N with hrdef
    obtain ⟨s, hs, hsd, hsr⟩ : ∃ s, s.Prime ∧ s ∣ Nat.card G ∧ s ≠ r := by
      by_cases e : r = p
      · exact ⟨q, hq, hqd, e ▸ hne⟩
      · exact ⟨p, hp, hpd, Ne.symm e⟩
    have : Fact s.Prime := ⟨hs⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' s hsd
    set Q := Subgroup.zpowers x with hQ
    have hQc : Nat.card Q = s := by rw [hQ, Nat.card_zpowers, hx]
    have top : N ⊔ Q = ⊤ := by
      by_contra hc
      have e := h.2 N (N ⊔ Q) n1 hc le_sup_left
      have hle : Q ≤ N := le_sup_right.trans e.ge
      have := Subgroup.card_dvd_of_le hle
      rw [hQc, ← hrdef] at this
      exact hsr ((Nat.prime_dvd_prime_iff_eq hs hr).1 this)
    have le : Nat.card G ∣ r * s := by
      have h3 : Q.map (QuotientGroup.mk' N) = ⊤ := by
        have h4 : (N ⊔ Q).map (QuotientGroup.mk' N) = ⊤ := by
          rw [top]
          exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
        rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq] at h4
      have h5 := Subgroup.card_map_dvd Q (QuotientGroup.mk' N)
      rw [h3, Subgroup.card_top, hQc] at h5
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, mul_comm r]
      exact mul_dvd_mul h5 dvd_rfl
    have ge : r * s ∣ Nat.card G :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hr hs).2 hsr.symm)
        (Subgroup.card_subgroup_dvd_card N) hsd
    exact ⟨r, s, hr, hs, Or.inr (Or.inr ⟨hsr.symm, Nat.dvd_antisymm le ge⟩)⟩

lemma card_order_prime_cyclic [IsCyclic G] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    Nat.card {H : Subgroup G // Nat.card H = p} = 1 := by
  classical
  have := Fintype.ofFinite G
  have h1 := card_subgroups_mul (G := G) hp
  have h2 : Nat.card {g : G // orderOf g = p} = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rwa [← Nat.card_eq_fintype_card]),
      Nat.totient_prime hp]
  have := hp.one_lt
  exact Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega) (by rw [h1, h2, one_mul])

lemma mid_two {p q : ℕ} (hpq : p ≠ q)
    (h : ∀ H : Subgroup G, (H ≠ ⊥ ∧ H ≠ ⊤) ↔ (Nat.card H = p ∨ Nat.card H = q)) :
    mid G = Nat.card {H : Subgroup G // Nat.card H = p} +
      Nat.card {H : Subgroup G // Nat.card H = q} := by
  have h1 : mid G = Set.ncard ({H : Subgroup G | Nat.card H = p} ∪ {H | Nat.card H = q}) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight h)
  rw [h1, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · rfl
  · rw [Set.disjoint_left]
    intro H a b
    exact hpq (a.symm.trans b)

lemma mid_cyclic_sq [IsCyclic G] {p : ℕ} (hp : p.Prime) (hc : Nat.card G = p ^ 2) :
    Flat G ∧ mid G = 1 := by
  have hc' : Nat.card G = p * p := by rw [hc, pow_two]
  obtain ⟨hf, key⟩ := flat_of_card hp hp hc'
  refine ⟨hf, ?_⟩
  have h2 := hp.two_le
  have iff : ∀ H : Subgroup G, (H ≠ ⊥ ∧ H ≠ ⊤) ↔ Nat.card H = p := by
    intro H
    refine ⟨fun h => (key H h.1 h.2).elim id id, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e, Subgroup.card_bot] at h; exact hp.ne_one h.symm
    · rw [e, Subgroup.card_top, hc'] at h
      exact (lt_mul_self hp.one_lt).ne' h
  rw [mid, Nat.card_congr (Equiv.subtypeEquivRight iff)]
  exact card_order_prime_cyclic hp (hc' ▸ dvd_mul_right p p)

lemma mid_cyclic_pq [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : Nat.card G = p * q) : Flat G ∧ mid G = 2 := by
  obtain ⟨hf, key⟩ := flat_of_card hp hq hc
  refine ⟨hf, ?_⟩
  have iff : ∀ H : Subgroup G, (H ≠ ⊥ ∧ H ≠ ⊤) ↔ (Nat.card H = p ∨ Nat.card H = q) := by
    intro H
    refine ⟨fun h => key H h.1 h.2, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e, Subgroup.card_bot] at h
      rcases h with h | h
      · exact hp.ne_one h.symm
      · exact hq.ne_one h.symm
    · rw [e, Subgroup.card_top, hc] at h
      rcases h with h | h
      · exact (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne' h
      · exact (lt_mul_of_one_lt_left hq.pos hp.one_lt).ne' h
  rw [mid_two hpq iff, card_order_prime_cyclic hp (hc ▸ dvd_mul_right p q),
    card_order_prime_cyclic hq (hc ▸ dvd_mul_left q p)]

lemma order_noncyclic (hnc : ¬ IsCyclic G) (g : G) : orderOf g ≠ Nat.card G :=
  fun e => hnc (isCyclic_of_orderOf_eq_card g e)

lemma mid_noncyclic_sq (hnc : ¬ IsCyclic G) {p : ℕ} (hp : p.Prime) (hc : Nat.card G = p ^ 2) :
    Flat G ∧ mid G = p + 1 := by
  have hc' : Nat.card G = p * p := by rw [hc, pow_two]
  obtain ⟨hf, key⟩ := flat_of_card hp hp hc'
  refine ⟨hf, ?_⟩
  have h2 := hp.two_le
  have iff : ∀ H : Subgroup G, (H ≠ ⊥ ∧ H ≠ ⊤) ↔ Nat.card H = p := by
    intro H
    refine ⟨fun h => (key H h.1 h.2).elim id id, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e, Subgroup.card_bot] at h; exact hp.ne_one h.symm
    · rw [e, Subgroup.card_top, hc'] at h
      exact (lt_mul_self hp.one_lt).ne' h
  rw [mid, Nat.card_congr (Equiv.subtypeEquivRight iff)]
  have ho : ∀ g : G, orderOf g = p ↔ g ≠ 1 := by
    intro g
    constructor
    · rintro h rfl
      rw [orderOf_one] at h
      exact hp.ne_one h.symm
    · intro h
      have hd : orderOf g ∣ p ^ 2 := hc ▸ orderOf_dvd_natCard g
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).1 hd
      interval_cases k
      · rw [pow_zero, orderOf_eq_one_iff] at e; exact absurd e h
      · rw [e, pow_one]
      · exact absurd (e.trans hc.symm) (order_noncyclic hnc g)
  have h3 := card_subgroups_mul (G := G) hp
  have h4 : Nat.card {g : G // orderOf g = p} = p ^ 2 - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight ho)]
    have := Fintype.ofFinite G
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hc]
  have h5 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := Nat.sq_sub_sq p 1
    simpa using this
  rw [h4, h5] at h3
  exact Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega) h3

lemma mid_noncyclic_pq (hnc : ¬ IsCyclic G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : Nat.card G = p * q) (N : Subgroup G) [N.Normal] (hN : Nat.card N = p) :
    mid G = p + 1 := by
  obtain ⟨hf, key⟩ := flat_of_card hp hq hc
  have iff : ∀ H : Subgroup G, (H ≠ ⊥ ∧ H ≠ ⊤) ↔ (Nat.card H = p ∨ Nat.card H = q) := by
    intro H
    refine ⟨fun h => key H h.1 h.2, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e, Subgroup.card_bot] at h
      rcases h with h | h
      · exact hp.ne_one h.symm
      · exact hq.ne_one h.symm
    · rw [e, Subgroup.card_top, hc] at h
      rcases h with h | h
      · exact (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne' h
      · exact (lt_mul_of_one_lt_left hq.pos hp.one_lt).ne' h
  have hidx : N.index = q := by
    have := N.card_mul_index
    rw [hN, hc] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have uniq : ∀ P : Subgroup G, Nat.card P = p → P = N := by
    intro P hP
    by_contra hne
    have N0 : N ≠ ⊥ := ((iff N).2 (Or.inl hN)).1
    have top : N ⊔ P = ⊤ := by
      by_contra hc'
      have e := hf.2 N (N ⊔ P) N0 hc' le_sup_left
      have hle : P ≤ N := le_sup_right.trans e.ge
      exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hN, hP]))
    have h3 : P.map (QuotientGroup.mk' N) = ⊤ := by
      have h4 : (N ⊔ P).map (QuotientGroup.mk' N) = ⊤ := by
        rw [top]
        exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
      rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq] at h4
    have h5 := Subgroup.card_map_dvd P (QuotientGroup.mk' N)
    rw [h3, Subgroup.card_top, ← Subgroup.index_eq_card, hidx, hP] at h5
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h5).symm
  have sp : Nat.card {H : Subgroup G // Nat.card H = p} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((uniq a.1 a.2).trans (uniq b.1 b.2).symm)⟩, ⟨⟨N, hN⟩⟩⟩
  have op : Nat.card {g : G // orderOf g = p} = p - 1 := by
    have := card_subgroups_mul (G := G) hp
    rw [sp, one_mul] at this
    exact this.symm
  have ho : ∀ g : G, orderOf g = q ↔ (g ≠ 1 ∧ ¬ orderOf g = p) := by
    intro g
    constructor
    · intro h
      refine ⟨?_, fun e => hpq (e.symm.trans h)⟩
      rintro rfl
      rw [orderOf_one] at h
      exact hq.ne_one h.symm
    · rintro ⟨h1, h2⟩
      exact (card_two_primes hp hq (hc ▸ orderOf_dvd_natCard g)
        (fun e => h1 (orderOf_eq_one_iff.1 e))
        (fun e => order_noncyclic hnc g (e.trans hc.symm))).resolve_left h2
  have oq : Nat.card {g : G // orderOf g = q} = p * (q - 1) := by
    have := Fintype.ofFinite G
    classical
    have h1 : Nat.card {g : G // orderOf g = q} + (Nat.card {g : G // orderOf g = p} + 1) =
        Nat.card G := by
      rw [Nat.card_eq_fintype_card (α := {g : G // orderOf g = q}),
        Nat.card_eq_fintype_card (α := {g : G // orderOf g = p}), Nat.card_eq_fintype_card (α := G),
        Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ (α := G)]
      have h2 : (Finset.univ.filter (fun g : G => orderOf g = p)).card + 1 =
          (insert 1 (Finset.univ.filter (fun g : G => orderOf g = p))).card := by
        rw [Finset.card_insert_of_notMem]
        simp [orderOf_one, hp.ne_one.symm]
      rw [h2, ← Finset.card_union_of_disjoint]
      · congr 1
        ext g
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases a : g = 1
        · exact Or.inr (Or.inl a)
        by_cases b : orderOf g = p
        · exact Or.inr (Or.inr b)
        exact Or.inl ((ho g).2 ⟨a, b⟩)
      · rw [Finset.disjoint_left]
        intro g hg hg'
        rw [Finset.mem_filter] at hg
        rcases Finset.mem_insert.1 hg' with e | e
        · exact ((ho g).1 hg.2).1 e
        · exact ((ho g).1 hg.2).2 (Finset.mem_filter.1 e).2
    rw [op, hc] at h1
    rw [Nat.mul_sub_one]
    have h3 := hp.one_lt
    omega
  have sq : Nat.card {H : Subgroup G // Nat.card H = q} = p := by
    have := card_subgroups_mul (G := G) hq
    rw [oq] at this
    have := hq.one_lt
    exact Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega) ‹_›
  rw [mid_two hpq iff, sp, sq, add_comm]

lemma iso_of_noncyclic_sq (hnc : ¬ IsCyclic G) {p : ℕ} (hp : p.Prime) (hc : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hc
  let : CommGroup G := { ‹Group G› with mul_comm := fun a b => mul_comm' a b }
  have hx : ∀ g : G, g ^ p = 1 := by
    intro g
    have hd : orderOf g ∣ p ^ 2 := hc ▸ orderOf_dvd_natCard g
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).1 hd
    apply orderOf_dvd_iff_pow_eq_one.1
    interval_cases k
    · rw [e, pow_zero]; exact one_dvd _
    · rw [e, pow_one]
    · exact absurd (e.trans hc.symm) (order_noncyclic hnc g)
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) (fun x => hx x.toMul)
  have : Finite (Additive G) := ‹Finite G›
  have hr : Module.finrank (ZMod p) (Additive G) = 2 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive G)
    rw [Nat.card_zmod] at h1
    have h2 : Nat.card (Additive G) = p ^ 2 := hc
    rw [h2] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  have e : Additive G ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hr, Module.finrank_prod, Module.finrank_self])
  exact ⟨AddEquiv.toMultiplicativeRight e.toAddEquiv⟩

end

lemma prodC (p : ℕ) (hp : p.Prime) :
    Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 ∧
    ¬ IsCyclic (Multiplicative (ZMod p × ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, pow_two]
  refine ⟨hc, fun h => ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod p × ZMod p))
  have h1 : g ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, Prod.ext_iff]
    simp
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hg, hc] at h2
  have h3 := Nat.le_of_dvd hp.pos h2
  have := hp.one_lt
  exact absurd h3 (not_le.2 (by rw [pow_two]; exact lt_mul_self hp.one_lt))

lemma cyc_zmod (n : ℕ) [NeZero n] : Finite (Multiplicative (ZMod n)) ∧
    Nat.card (Multiplicative (ZMod n)) = n :=
  ⟨inferInstance, by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩

lemma s3_mid : Flat S3 ∧ mid S3 = 4 := by
  have hc : Nat.card S3 = 3 * 2 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nc : ¬ IsCyclic S3 := by
    intro h
    let := IsCyclic.commGroup (α := S3)
    have : ∀ a b : S3, a * b = b * a := fun a b => mul_comm a b
    exact absurd (this (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
  exact ⟨(flat_of_card Nat.prime_three Nat.prime_two hc).1,
    mid_noncyclic_pq nc Nat.prime_three Nat.prime_two (by decide) hc (alternatingGroup (Fin 3)) hA⟩

/-- x.grp.order.order-isomorphism.17.solution -/
theorem iso17 :
    -- (b)
    (∀ (G : Type u) [Group G] [Finite G], Flat G → ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ →
      (Nat.card H).Prime) ∧
    -- (c), cyclic groups
    (∀ (G : Type u) [Group G] [Finite G] [IsCyclic G],
      (Flat G ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (Nat.card G = p ∨ Nat.card G = p ^ 2 ∨ (p ≠ q ∧ Nat.card G = p * q))) ∧
      (∀ p : ℕ, p.Prime → Nat.card G = p → mid G = 0) ∧
      (∀ p : ℕ, p.Prime → Nat.card G = p ^ 2 → mid G = 1) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.card G = p * q → mid G = 2)) ∧
    -- (c), groups that are not cyclic
    (∀ (G : Type u) [Group G] [Finite G], ¬ IsCyclic G →
      (Flat G ↔ (∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 2) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q)) ∧
      (∀ p : ℕ, p.Prime → Nat.card G = p ^ 2 →
        mid G = p + 1 ∧ Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.card G = p * q →
        (∀ N : Subgroup G, N.Normal → Nat.card N = p → mid G = p + 1) ∧
        (∃ N : Subgroup G, N.Normal ∧ (Nat.card N = p ∨ Nat.card N = q)))) ∧
    -- every prime gives p + 1
    (∀ p : ℕ, p.Prime → Flat (Multiplicative (ZMod p × ZMod p)) ∧
      mid (Multiplicative (ZMod p × ZMod p)) = p + 1) ∧
    -- (a), n = 3 and n = 4
    ((Flat V4 ∧ mid V4 = 3) ∧ (Flat S3 ∧ mid S3 = 4) ∧
      (Flat (Multiplicative (ZMod 3 × ZMod 3)) ∧ mid (Multiplicative (ZMod 3 × ZMod 3)) = 4)) ∧
    -- the values that occur, and (d)
    (∀ n : ℕ, (∃ (G : Type) (_ : Group G) (_ : Finite G), Flat G ∧ mid G = n) ↔
      (n ≤ 2 ∨ ∃ p : ℕ, p.Prime ∧ n = p + 1)) ∧
    (¬ (∃ (G : Type) (_ : Group G) (_ : Finite G), Flat G ∧ mid G = 5)) ∧
    (¬ (∃ (G : Type) (_ : Group G) (_ : Finite G), Flat G ∧ mid G = 7)) ∧
    (∀ n ≤ 9, (∃ (G : Type) (_ : Group G) (_ : Finite G), Flat G ∧ mid G = n) ↔
      n ∈ ({0, 1, 2, 3, 4, 6, 8} : Finset ℕ)) := by
  have prod : ∀ p : ℕ, p.Prime → Flat (Multiplicative (ZMod p × ZMod p)) ∧
      mid (Multiplicative (ZMod p × ZMod p)) = p + 1 := by
    intro p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    exact mid_noncyclic_sq (prodC p hp).2 hp (prodC p hp).1
  have vals : ∀ n : ℕ, (∃ (G : Type) (_ : Group G) (_ : Finite G), Flat G ∧ mid G = n) ↔
      (n ≤ 2 ∨ ∃ p : ℕ, p.Prime ∧ n = p + 1) := by
    intro n
    constructor
    · rintro ⟨G, _, _, hf, rfl⟩
      obtain ⟨p, q, hp, hq, h⟩ := flat_card hf
      by_cases hcy : IsCyclic G
      · left
        rcases h with h | h | ⟨hpq, h⟩
        · rw [(flat_of_prime_card hp h).2]; omega
        · rw [(mid_cyclic_sq hp h).2]; omega
        · rw [(mid_cyclic_pq hp hq hpq h).2]
      · right
        rcases h with h | h | ⟨hpq, h⟩
        · have : Fact p.Prime := ⟨hp⟩
          exact absurd (isCyclic_of_prime_card h) hcy
        · exact ⟨p, hp, (mid_noncyclic_sq hcy hp h).2⟩
        · have normal : ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = p ∨ Nat.card N = q) := by
            have sq : Squarefree (Nat.card G) := by
              rw [h, Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 hpq)]
              exact ⟨(Nat.prime_iff.1 hp).squarefree, (Nat.prime_iff.1 hq).squarefree⟩
            have : IsZGroup G := IsZGroup.of_squarefree sq
            have := hf.1
            by_cases hc : commutator G = ⊥
            · exfalso
              apply hcy
              have comm : ∀ a b : G, a * b = b * a := by
                intro a b
                have : ⁅a, b⁆ ∈ commutator G :=
                  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
                rw [hc, Subgroup.mem_bot] at this
                exact commutatorElement_eq_one_iff_mul_comm.1 this
              let : CommGroup G := { ‹Group G› with mul_comm := comm }
              infer_instance
            · have h2 := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
              exact ⟨commutator G, inferInstance,
                (flat_of_card hp hq h).2 _ hc h2⟩
          obtain ⟨N, hN, e | e⟩ := normal
          · exact ⟨p, hp, mid_noncyclic_pq hcy hp hq hpq h N e⟩
          · exact ⟨q, hq, mid_noncyclic_pq hcy hq hp hpq.symm (h.trans (mul_comm _ _)) N e⟩
    · rintro (h | ⟨p, hp, rfl⟩)
      · interval_cases n
        · have := (cyc_zmod 2).2
          exact ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
            flat_of_prime_card Nat.prime_two this⟩
        · have : Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 := (cyc_zmod 4).2
          exact ⟨Multiplicative (ZMod 4), inferInstance, inferInstance,
            mid_cyclic_sq Nat.prime_two this⟩
        · have : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := (cyc_zmod 6).2
          exact ⟨Multiplicative (ZMod 6), inferInstance, inferInstance,
            mid_cyclic_pq Nat.prime_two Nat.prime_three (by decide) this⟩
      · have : NeZero p := ⟨hp.ne_zero⟩
        exact ⟨Multiplicative (ZMod p × ZMod p), inferInstance, inferInstance, prod p hp⟩
  have small : ∀ n ≤ 9, (n ≤ 2 ∨ ∃ p : ℕ, p.Prime ∧ n = p + 1) ↔
      n ∈ ({0, 1, 2, 3, 4, 6, 8} : Finset ℕ) := by
    intro n hn
    have key : (∃ p : ℕ, p.Prime ∧ n = p + 1) ↔ (1 ≤ n ∧ (n - 1).Prime) := by
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨by omega, by simpa using hp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨n - 1, h2, by omega⟩
    rw [key]
    interval_cases n <;> decide
  refine ⟨fun G _ _ h => flat_prime h, ?_, ?_, prod, ?_, vals, ?_, ?_,
    fun n hn => (vals n).trans (small n hn)⟩
  · intro G _ _ _
    refine ⟨⟨flat_card, ?_⟩, fun p hp h => (flat_of_prime_card hp h).2,
      fun p hp h => (mid_cyclic_sq hp h).2, fun p q hp hq hpq h => (mid_cyclic_pq hp hq hpq h).2⟩
    rintro ⟨p, q, hp, hq, h | h | ⟨hpq, h⟩⟩
    · exact (flat_of_prime_card hp h).1
    · exact (mid_cyclic_sq hp h).1
    · exact (mid_cyclic_pq hp hq hpq h).1
  · intro G _ _ hnc
    refine ⟨⟨fun hf => ?_, ?_⟩, fun p hp h => ⟨(mid_noncyclic_sq hnc hp h).2,
      iso_of_noncyclic_sq hnc hp h⟩, fun p q hp hq hpq h => ⟨fun N _ hN =>
      mid_noncyclic_pq hnc hp hq hpq h N hN, ?_⟩⟩
    · obtain ⟨p, q, hp, hq, h | h | ⟨hpq, h⟩⟩ := flat_card hf
      · have : Fact p.Prime := ⟨hp⟩
        exact absurd (isCyclic_of_prime_card h) hnc
      · exact Or.inl ⟨p, hp, h⟩
      · exact Or.inr ⟨p, q, hp, hq, hpq, h⟩
    · rintro (⟨p, hp, h⟩ | ⟨p, q, hp, hq, hpq, h⟩)
      · exact (mid_noncyclic_sq hnc hp h).1
      · exact (flat_of_card hp hq h).1
    · have sq : Squarefree (Nat.card G) := by
        rw [h, Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 hpq)]
        exact ⟨(Nat.prime_iff.1 hp).squarefree, (Nat.prime_iff.1 hq).squarefree⟩
      have : IsZGroup G := IsZGroup.of_squarefree sq
      have := (flat_of_card hp hq h).1.1
      by_cases hc : commutator G = ⊥
      · exfalso
        apply hnc
        have comm : ∀ a b : G, a * b = b * a := by
          intro a b
          have : ⁅a, b⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hc, Subgroup.mem_bot] at this
          exact commutatorElement_eq_one_iff_mul_comm.1 this
        let : CommGroup G := { ‹Group G› with mul_comm := comm }
        infer_instance
      · exact ⟨commutator G, inferInstance, (flat_of_card hp hq h).2 _ hc
          (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne⟩
  · have : NeZero 3 := ⟨by decide⟩
    exact ⟨prod 2 Nat.prime_two, s3_mid, prod 3 Nat.prime_three⟩
  · rw [vals]
    rintro (h | ⟨p, hp, h⟩)
    · omega
    · obtain rfl : p = 4 := by omega
      exact absurd hp (by decide)
  · rw [vals]
    rintro (h | ⟨p, hp, h⟩)
    · omega
    · obtain rfl : p = 6 := by omega
      exact absurd hp (by decide)

end Arche.Lessons.Sol.L2.B26
