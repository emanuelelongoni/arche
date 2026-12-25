import Mathlib

/-! Certificates for the fixed drills of `dev.grp.products.complement.transversal-subgroup`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ComplementTransversal

open Pointwise

/-- `H` is a complement of `N`: every element is a product `nh`, and only `e` lies in both. -/
def Complement {G : Type*} [Group G] (N H : Subgroup G) : Prop :=
  (N : Set G) * (H : Set G) = Set.univ ∧ N ⊓ H = ⊥

/-! ### Lines modulo three -/

/-- The pairs of residues modulo `3`. -/
abbrev Pairs : Type := ZMod 3 × ZMod 3

/-- The subgroup of the pairs `(0, y)`. -/
def zeroFirst : AddSubgroup Pairs where
  carrier := {p | p.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1 + b.1 = 0
    rw [show a.1 = 0 from ha, show b.1 = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change -a.1 = 0
    rw [show a.1 = 0 from ha, neg_zero]

/-- The five sets, in the order of the drill. -/
def option : Fin 5 → Finset Pairs := ![
  Finset.univ.filter fun p => p.2 = 0,
  Finset.univ.filter fun p => p.2 = p.1,
  {(0, 0), (1, 0), (2, 1)},
  Finset.univ.filter fun p => p.2 = 2 * p.1,
  Finset.univ.filter fun p => p.1 = 0]

/-- The set is a subgroup. -/
def IsSub (S : Finset Pairs) : Prop := ∃ H : AddSubgroup Pairs, (H : Set Pairs) = S

/-- The set has exactly one element in each coset of the pairs `(0, y)`. -/
def OneInEach (S : Finset Pairs) : Prop :=
  ∀ q : Pairs ⧸ zeroFirst, ∃! s : Pairs, s ∈ S ∧ (s : Pairs ⧸ zeroFirst) = q

/-- Two pairs lie in the same coset of the pairs `(0, y)` exactly when their first entries agree. -/
theorem same_coset (p q : Pairs) : (p : Pairs ⧸ zeroFirst) = q ↔ p.1 = q.1 := by
  rw [QuotientAddGroup.eq]
  change -p.1 + q.1 = 0 ↔ _
  rw [neg_add_eq_zero]

/-- A finite test for `IsSub`. -/
theorem isSub_iff (S : Finset Pairs) :
    IsSub S ↔ (0 : Pairs) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S := by
  constructor
  · rintro ⟨H, hH⟩
    have m : ∀ x, x ∈ S ↔ x ∈ H := fun x => by
      rw [← Finset.mem_coe, ← hH, SetLike.mem_coe]
    simp only [m]
    exact ⟨H.zero_mem, fun a ha b hb => H.sub_mem ha hb⟩
  · rintro ⟨h0, hs⟩
    exact ⟨AddSubgroup.ofSub (S : Set Pairs) ⟨0, h0⟩
      (fun a ha b hb => by simpa [sub_eq_add_neg] using hs a ha b hb), rfl⟩

/-- A finite test for `OneInEach`: one element for each first entry. -/
theorem oneInEach_iff (S : Finset Pairs) :
    OneInEach S ↔ ∀ x : ZMod 3, (S.filter fun p => p.1 = x).card = 1 := by
  have key : ∀ x : ZMod 3, (S.filter fun p => p.1 = x).card = 1 ↔
      ∃! s : Pairs, s ∈ S ∧ (s : Pairs ⧸ zeroFirst) = ((x, 0) : Pairs) := by
    intro x
    rw [Finset.card_eq_one_iff_existsUnique]
    simp only [Finset.mem_filter, same_coset]
  constructor
  · exact fun h x => (key x).2 (h _)
  · intro h q
    induction q using QuotientAddGroup.induction_on with
    | H p =>
      have e : (p : Pairs ⧸ zeroFirst) = ((p.1, 0) : Pairs) := (same_coset _ _).2 rfl
      rw [e]
      exact (key p.1).1 (h p.1)

/-- `dev.grp.products.complement.transversal-subgroup/lines-modulo-three`: of the five sets, exactly
the first, second and fourth are subgroups with one element in each coset of `N`. The cosets are
the sets of three pairs with a common first entry. The third set has one element in each coset, but
is no subgroup, because `(1, 0) + (1, 0) = (2, 0)` is not in it. The last is `N`, a subgroup with
three elements in one coset and none in the others. -/
theorem lines_modulo_three :
    (∀ i : Fin 5, (IsSub (option i) ∧ OneInEach (option i)) ↔ i = 0 ∨ i = 1 ∨ i = 3) ∧
    (∀ p q : Pairs, (p : Pairs ⧸ zeroFirst) = q ↔ p.1 = q.1) ∧
    (∀ x : ZMod 3, (Finset.univ.filter fun p : Pairs => p.1 = x).card = 3) ∧
    (OneInEach (option 2) ∧ ¬ IsSub (option 2) ∧ ((1, 0) : Pairs) ∈ option 2 ∧
      ((1, 0) + (1, 0) : Pairs) = (2, 0) ∧ ((2, 0) : Pairs) ∉ option 2) ∧
    ((option 4 : Set Pairs) = zeroFirst ∧ IsSub (option 4) ∧
      ∀ x : ZMod 3, ((option 4).filter fun p => p.1 = x).card = if x = 0 then 3 else 0) := by
  simp only [isSub_iff, oneInEach_iff]
  refine ⟨by decide, same_coset, by decide, by decide, ?_, by decide, by decide⟩
  ext p
  simp [option, zeroFirst]

/-! ### An odd half -/

/-- In a finite group of even order the number of elements with `x² = e` is even. -/
theorem even_single {G : Type*} [Group G] [Finite G] (h : Even (Nat.card G)) :
    Even {x : G | x ^ 2 = 1}.ncard := by
  classical
  have := Fintype.ofFinite G
  have hs : {x : G | x ^ 2 = 1} = Function.fixedPoints (Inv.inv : G → G) := by
    ext x
    rw [Set.mem_ofPred_eq, Function.mem_fixedPoints, Function.IsFixedPt, sq,
      mul_eq_one_iff_inv_eq]
  have m := Equiv.Perm.card_fixedPoints_modEq (f := (Inv.inv : G → G)) (p := 2) (n := 1)
    (by ext x; simp)
  rw [hs, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.even_iff]
  rw [Nat.card_eq_fintype_card, Nat.even_iff] at h
  exact (show _ % 2 = _ % 2 from m.symm).trans h

/-- `dev.grp.products.complement.transversal-subgroup/odd-half`: a subgroup `N` of index two and odd
order in a finite group is normal and has a complement. The steps of the explanation: the number of
`x` with `x² = e` is even, there is `t ≠ e` with `t² = e`, every such `t` lies outside `N`, and
for every such `t` the set `{e, t}` is a complement of `N`. -/
theorem odd_half {G : Type*} [Group G] [Finite G] (N : Subgroup G) (hi : N.index = 2)
    (ho : Odd (Nat.card N)) :
    N.Normal ∧ (∃ H : Subgroup G, Complement N H) ∧
    Even (Nat.card G) ∧ Even {x : G | x ^ 2 = 1}.ncard ∧
    (∃ t : G, t ≠ 1 ∧ t ^ 2 = 1) ∧
    ∀ t : G, t ≠ 1 → t ^ 2 = 1 → t ∉ N ∧
      ∃ H : Subgroup G, (H : Set G) = {1, t} ∧ Complement N H := by
  have he : Even (Nat.card G) := ⟨Nat.card N, by rw [← N.card_mul_index, hi, mul_two]⟩
  have hex : ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 := by
    by_contra hc
    push Not at hc
    have : {x : G | x ^ 2 = 1} = {1} := by
      ext x
      exact ⟨fun hx => by_contra fun h => hc x h hx, by rintro rfl; simp⟩
    have h2 := even_single he
    rw [this, Set.ncard_singleton] at h2
    exact absurd h2 (by decide)
  have main : ∀ t : G, t ≠ 1 → t ^ 2 = 1 → t ∉ N ∧
      ∃ H : Subgroup G, (H : Set G) = {1, t} ∧ Complement N H := by
    intro t h1 h2
    have hn : t ∉ N := by
      intro hm
      have o : orderOf t = 2 := orderOf_eq_prime h2 h1
      have d : orderOf t ∣ Nat.card N := N.orderOf_dvd_natCard hm
      rw [o] at d
      exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 d)
    have htt : t * t = 1 := by rw [← sq, h2]
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left htt
    refine ⟨hn, { carrier := {1, t}, one_mem' := by simp, mul_mem' := ?_, inv_mem' := ?_ },
      rfl, ?_, ?_⟩
    · rintro a b (rfl | rfl) (rfl | rfl) <;> simp [htt]
    · rintro a (rfl | rfl) <;> simp [hti]
    · refine Set.eq_univ_of_forall fun g => ?_
      by_cases hg : g ∈ N
      · exact ⟨g, hg, 1, Or.inl rfl, mul_one g⟩
      · exact ⟨g * t, (Subgroup.mul_mem_iff_of_index_two hi).2 (by simp [hg, hn]), t, Or.inr rfl,
          by simp [mul_assoc, htt]⟩
    · refine (Subgroup.eq_bot_iff_forall _).2 ?_
      rintro x ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd hx hn
  obtain ⟨t, h1, h2⟩ := hex
  obtain ⟨-, H, -, hH⟩ := main t h1 h2
  exact ⟨Subgroup.normal_of_index_eq_two hi, ⟨H, hH⟩, he, even_single he, ⟨t, h1, h2⟩, main⟩

/-! ### Meeting in two elements -/

/-- The cosets of `N` that contain an element of `H`. -/
def reached {G : Type*} [Group G] (N H : Subgroup G) : Set (G ⧸ N) :=
  {q | ∃ h ∈ H, (h : G ⧸ N) = q}

/-- The product set of a normal subgroup `N` with `H` is the union of the cosets of `N` that
contain an element of `H`. -/
theorem product_eq_union {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    (N : Set G) * (H : Set G) = {g : G | (g : G ⧸ N) ∈ reached N H} := by
  ext g
  constructor
  · rintro ⟨n, hn, h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    rw [QuotientGroup.eq, ← mul_assoc]
    simpa using (inferInstance : N.Normal).conj_mem n hn h⁻¹
  · rintro ⟨h, hh, e⟩
    rw [QuotientGroup.eq] at e
    refine ⟨g * h⁻¹, ?_, h, hh, by simp⟩
    simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ e h

/-- `H` has `|N ∩ H|` elements in each coset of `N` that it reaches. -/
theorem in_each {G : Type*} [Group G] (N H : Subgroup G) {q : G ⧸ N} (hq : q ∈ reached N H) :
    {h : G | h ∈ H ∧ (h : G ⧸ N) = q}.ncard = Nat.card (N ⊓ H : Subgroup G) := by
  obtain ⟨a, ha, rfl⟩ := hq
  have : {h : G | h ∈ H ∧ (h : G ⧸ N) = a} = (fun x => a * x) '' ((N ⊓ H : Subgroup G) : Set G) := by
    ext h
    constructor
    · rintro ⟨hh, e⟩
      exact ⟨a⁻¹ * h, ⟨QuotientGroup.eq.1 e.symm, H.mul_mem (H.inv_mem ha) hh⟩, by simp⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨H.mul_mem ha hx', (QuotientGroup.eq.2 (by simpa using hx)).symm⟩
  rw [this, Set.ncard_image_of_injective _ (mul_right_injective a), ← Nat.card_coe_set_eq]
  rfl

/-- The number of cosets of `N` that `H` reaches is the index of `N ∩ H` in `H`. -/
theorem ncard_reached {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    (reached N H).ncard = N.relIndex H := by
  have e : reached N H = (((QuotientGroup.mk' N).comp H.subtype).range : Set (G ⧸ N)) := by
    ext q
    simp [reached]
  rw [e, ← Nat.card_coe_set_eq]
  change Nat.card ((QuotientGroup.mk' N).comp H.subtype).range = _
  rw [← Subgroup.index_ker, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl

/-- The situation of the drill `meet-in-two`: orders `24`, `4`, `6`, and `2` for the
intersection, with `N` normal. -/
def Situation {G : Type*} [Group G] (N H : Subgroup G) : Prop :=
  N.Normal ∧ Nat.card G = 24 ∧ Nat.card N = 4 ∧ Nat.card H = 6 ∧ Nat.card (N ⊓ H : Subgroup G) = 2

/-- `dev.grp.products.complement.transversal-subgroup/meet-in-two`: in every group with these orders
`NH` has `12` elements, `3` cosets of `N` contain an element of `H`, and `H` has `2` elements in
each of them. `N` has `6` cosets, `NH` is the union of the three, the other three contain
no element of `H`, and `H` is not a complement. Such groups exist: the residues modulo `24`. -/
theorem meet_in_two :
    (∀ (G : Type*) [Group G] (N H : Subgroup G), Situation N H →
      ((N : Set G) * (H : Set G)).ncard = 12 ∧
      (reached N H).ncard = 3 ∧
      (∀ q ∈ reached N H, {h : G | h ∈ H ∧ (h : G ⧸ N) = q}.ncard = 2) ∧
      Nat.card (G ⧸ N) = 6 ∧
      (N : Set G) * (H : Set G) = {g : G | (g : G ⧸ N) ∈ reached N H} ∧
      (reached N H)ᶜ.ncard = 3 ∧
      ¬ Complement N H) ∧
    ∃ N H : Subgroup (Multiplicative (ZMod 24)), Situation N H := by
  constructor
  · rintro G _ N H ⟨hN, hG, h4, h6, h2⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have r : (reached N H).ncard = 3 := by
      have := N.relIndex_mul_card H
      rw [ncard_reached]
      rw [h2, h6] at this
      omega
    have c : Nat.card (G ⧸ N) = 6 := by
      have := N.card_mul_index
      rw [h4, hG] at this
      change N.index = 6
      omega
    have p : ((N : Set G) * (H : Set G)).ncard = 12 := by
      have a := (N.relIndex_mul_card (N ⊔ H))
      rw [inf_of_le_left le_sup_left, sup_comm, Subgroup.relIndex_sup_right, ← ncard_reached, r,
        h4, sup_comm] at a
      rw [← Subgroup.normal_mul, ← Nat.card_coe_set_eq]
      exact a.symm
    refine ⟨p, r, fun q hq => (in_each N H hq).trans h2, c, product_eq_union N H, ?_, ?_⟩
    · have := Set.ncard_add_ncard_compl (reached N H)
      omega
    · rintro ⟨-, h⟩
      rw [h] at h2
      simp at h2
  · refine ⟨(powMonoidHom 4).ker, (powMonoidHom 6).ker, inferInstance, by simp, ?_, ?_, ?_⟩
    · change Nat.card {a : Multiplicative (ZMod 24) // a ^ 4 = 1} = 4
      rw [Nat.card_eq_fintype_card]
      decide
    · change Nat.card {a : Multiplicative (ZMod 24) // a ^ 6 = 1} = 6
      rw [Nat.card_eq_fintype_card]
      decide
    · change Nat.card {a : Multiplicative (ZMod 24) // a ^ 4 = 1 ∧ a ^ 6 = 1} = 2
      rw [Nat.card_eq_fintype_card]
      decide

/-! ### The coordinate in `N` -/

/-- The pairs of residues modulo `2`, written multiplicatively. -/
abbrev Four : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The element `(x, y)` of `Four`. -/
def pair (x y : ZMod 2) : Four := Multiplicative.ofAdd (x, y)

/-- The pairs `(0, y)`. -/
def fourN : Subgroup Four where
  carrier := {p | p = pair 0 0 ∨ p = pair 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by change ∀ {a b : Four}, _ ∨ _ → _ ∨ _ → _ ∨ _; decide
  inv_mem' := by change ∀ {a : Four}, _ ∨ _ → _ ∨ _; decide

/-- The pairs `(x, 0)`. -/
def fourH : Subgroup Four where
  carrier := {p | p = pair 0 0 ∨ p = pair 1 0}
  one_mem' := Or.inl rfl
  mul_mem' := by change ∀ {a b : Four}, _ ∨ _ → _ ∨ _ → _ ∨ _; decide
  inv_mem' := by change ∀ {a : Four}, _ ∨ _ → _ ∨ _; decide

/-- The pairs `(x, x)`. -/
def fourK : Subgroup Four where
  carrier := {p | p = pair 0 0 ∨ p = pair 1 1}
  one_mem' := Or.inl rfl
  mul_mem' := by change ∀ {a b : Four}, _ ∨ _ → _ ∨ _ → _ ∨ _; decide
  inv_mem' := by change ∀ {a : Four}, _ ∨ _ → _ ∨ _; decide

/-- `fourH` and `fourK` are complements of `fourN`. -/
theorem four_complements : Complement fourN fourH ∧ Complement fourN fourK := by
  refine ⟨⟨Set.eq_univ_of_forall ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩,
    ⟨Set.eq_univ_of_forall ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩⟩
  · change ∀ g : Four, ∃ n, (n = pair 0 0 ∨ n = pair 0 1) ∧
      ∃ h, (h = pair 0 0 ∨ h = pair 1 0) ∧ n * h = g
    decide
  · change ∀ g : Four, (g = pair 0 0 ∨ g = pair 0 1) ∧ (g = pair 0 0 ∨ g = pair 1 0) → g = 1
    decide
  · change ∀ g : Four, ∃ n, (n = pair 0 0 ∨ n = pair 0 1) ∧
      ∃ h, (h = pair 0 0 ∨ h = pair 1 1) ∧ n * h = g
    decide
  · change ∀ g : Four, (g = pair 0 0 ∨ g = pair 0 1) ∧ (g = pair 0 0 ∨ g = pair 1 1) → g = 1
    decide

/-- `dev.grp.products.complement.transversal-subgroup/coordinate-depends`: the part in `N` need not
be the same for two complements. The example is that of the explanation, with
`(1, 1) = (0, 1) + (1, 0) = (0, 0) + (1, 1)`. In every group the cosets `Nh`, `Ng`, `Nk` agree, and
the parts in `N` agree for all elements only if the two complements are equal. -/
theorem coordinate_depends :
    (¬ ∀ (G : Type) [Group G] (N H K : Subgroup G) [N.Normal], Complement N H → Complement N K →
      ∀ n ∈ N, ∀ n' ∈ N, ∀ h ∈ H, ∀ k ∈ K, n * h = n' * k → n = n') ∧
    (Complement fourN fourH ∧ Complement fourN fourK ∧
      pair 0 1 ∈ fourN ∧ pair 1 0 ∈ fourH ∧ pair 1 1 = pair 0 1 * pair 1 0 ∧
      pair 0 0 ∈ fourN ∧ pair 1 1 ∈ fourK ∧ pair 1 1 = pair 0 0 * pair 1 1 ∧
      pair 0 1 ≠ pair 0 0) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), ∀ n ∈ N, ∀ h : G,
      (fun m => m * h) '' (N : Set G) = (fun m => m * (n * h)) '' (N : Set G)) ∧
    (∀ (G : Type*) [Group G] (N H K : Subgroup G), Complement N H → Complement N K →
      ((∀ n ∈ N, ∀ n' ∈ N, ∀ h ∈ H, ∀ k ∈ K, n * h = n' * k → n = n') ↔ H = K)) := by
  have ex : pair 0 1 ≠ pair 0 0 := by decide
  refine ⟨fun hall => ex ?_, ⟨four_complements.1, four_complements.2, Or.inr rfl, Or.inr rfl, rfl,
    Or.inl rfl, Or.inr rfl, rfl, ex⟩, ?_, ?_⟩
  · exact hall Four fourN fourH fourK four_complements.1 four_complements.2 _ (Or.inr rfl) _
      (Or.inl rfl) (pair 1 0) (Or.inr rfl) (pair 1 1) (Or.inr rfl) rfl
  · intro G _ N n hn h
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m * n⁻¹, N.mul_mem hm (N.inv_mem hn), by simp [mul_assoc]⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m * n, N.mul_mem hm hn, by simp [mul_assoc]⟩
  · intro G _ N H K hH hK
    have sub : ∀ A B : Subgroup G, Complement N B →
        (∀ n ∈ N, ∀ n' ∈ N, ∀ a ∈ A, ∀ b ∈ B, n * a = n' * b → n = n') → A ≤ B := by
      intro A B hB hall a ha
      obtain ⟨n, hn, b, hb, e⟩ : a ∈ (N : Set G) * (B : Set G) := hB.1 ▸ Set.mem_univ a
      have h1 : (1 : G) = n := hall 1 N.one_mem n hn a ha b hb (by simpa using e.symm)
      have : b = a := by simpa [← h1] using e
      exact this ▸ hb
    constructor
    · intro hall
      exact le_antisymm (sub H K hK hall)
        (sub K H hH fun n hn n' hn' k hk h hh e => (hall n' hn' n hn h hh k hk e.symm).symm)
    · rintro rfl n hn n' hn' h hh k hk e
      have hm : n'⁻¹ * n ∈ N ⊓ H :=
        ⟨N.mul_mem (N.inv_mem hn') hn, by
          have : n'⁻¹ * n = k * h⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]
          rw [this]
          exact H.mul_mem hk (H.inv_mem hh)⟩
      rw [hH.2, Subgroup.mem_bot, inv_mul_eq_one] at hm
      exact hm.symm

end Arche.Drills.Items.ComplementTransversal
