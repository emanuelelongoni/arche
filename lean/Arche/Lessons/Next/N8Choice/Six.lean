import Arche.Lessons.First.W1Maps.InheritedChoice
import Arche.Lessons.Next.N8Choice.FairRule
import Arche.Lessons.Next.N8Choice.SmallSets
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! `x.set.choice.six.solution`: no symmetry of order two or three. -/

namespace Arche.Lessons.Next.N8Choice.Six

open SmallSets
open PairsToFour (votes)

universe u v

/-! ### Step 1: four elements and their triples -/

/-- The choices `1` from `123`, `2` from `124`, `1` from `134`, `2` from `234`, for the set
`{0, 1, 2, 3}` in place of `{1, 2, 3, 4}`. -/
def fromTriples : Choices 3 (Fin 4) := fun P =>
  ⟨if 2 ∈ P.1 ∧ 3 ∈ P.1 then (if 0 ∈ P.1 then 0 else 1) else if 2 ∈ P.1 then 0 else 1, by
    revert P; decide⟩

/-- The two exchanges at once. -/
def twoSwaps : Fin 4 ≃ Fin 4 := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Step 1, part (a). The two exchanges respect the choices and leave nobody in place. -/
theorem no_rule : ¬ HasFairRule.{u} 3 4 :=
  no_fairRule (Nat.card_fin 4) fromTriples {twoSwaps}
    (by
      rintro _ rfl
      unfold Carries
      decide)
    (fun x => ⟨_, rfl, by revert x; decide⟩)

/-! ### Step 2: which symmetries remain -/

section Symmetries

variable {S : Type u}

/-- If a bijection carries a pair or a triple to itself, it leaves the chosen element in place. -/
lemma chosen_fixed {k : ℕ} {c : Choices k S} {g : S ≃ S} (hg : Carries g c c)
    (P : {P : Finset S // P.card = k}) (hP : image g P = P) : g (c P).1 = (c P).1 := by
  rw [← hg P, hP]

/-- Step 2. A bijection that respects the choices from pairs does not have order `2`. -/
lemma order_ne_two {c : Choices 2 S} {g : S ≃ S} (hg : Carries g c c) : orderOf g ≠ 2 := by
  classical
  intro h
  have sq : ∀ x, g (g x) = x := fun x => by
    have := pow_orderOf_eq_one g
    rw [h, sq] at this
    exact Equiv.congr_fun this x
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
    by_contra! all
    have : g = 1 := Equiv.ext all
    simp [this] at h
  let P : {P : Finset S // P.card = 2} := ⟨{a, g a}, Finset.card_pair (Ne.symm ha)⟩
  have hP : image g P = P := Subtype.ext (by
    simp [image, P, sq, Finset.pair_comm])
  have fixed := chosen_fixed hg P hP
  have mem : (c P).1 ∈ ({a, g a} : Finset S) := (c P).2
  rw [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with e | e
  · rw [e] at fixed
    exact ha fixed
  · rw [e, sq] at fixed
    exact ha fixed.symm

/-- Step 2. A bijection that respects the choices from triples does not have order `3`. -/
lemma order_ne_three {c : Choices 3 S} {g : S ≃ S} (hg : Carries g c c) : orderOf g ≠ 3 := by
  classical
  intro h
  have cube : ∀ x, g (g (g x)) = x := fun x => by
    have := pow_orderOf_eq_one g
    rw [h, pow_succ, sq] at this
    exact Equiv.congr_fun this x
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
    by_contra! all
    have : g = 1 := Equiv.ext all
    simp [this] at h
  have h2 : g (g a) ≠ g a := fun e => ha (g.injective e)
  have h3 : a ≠ g (g a) := fun e => ha (by have := cube a; rwa [← e] at this)
  -- the circle `a, g a, g (g a)`
  let P : {P : Finset S // P.card = 3} :=
    ⟨{a, g a, g (g a)}, Finset.card_eq_three.mpr ⟨_, _, _, ha.symm, h3, h2.symm, rfl⟩⟩
  have hP : image g P = P := Subtype.ext (by
    ext x
    simp only [image, P, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, cube,
      Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have fixed := chosen_fixed hg P hP
  have mem : (c P).1 ∈ ({a, g a, g (g a)} : Finset S) := (c P).2
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with e | e | e
  · rw [e] at fixed
    exact ha fixed
  · rw [e] at fixed
    exact h2 fixed
  · rw [e, cube] at fixed
    exact h3 fixed

/-! ### Step 3: six elements -/

/-- The bijections that respect all choices from pairs and triples, with their products, inverses and
powers. -/
def symmetries (c : Choices 2 S) (d : Choices 3 S) : Subgroup (Equiv.Perm S) where
  carrier := {g | Carries g c c ∧ Carries g d d}
  one_mem' := ⟨Carries.refl c, Carries.refl d⟩
  mul_mem' := fun ha hb => ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
  inv_mem' := fun ha => ⟨ha.1.symm, ha.2.symm⟩

/-- Step 3. The order of a bijection that respects the choices is not divisible by `2` or `3`:
otherwise a power of it would have order `2` or `3`, against Step 2. -/
lemma order_not_dvd [Finite S] {c : Choices 2 S} {d : Choices 3 S} {g : Equiv.Perm S}
    (hg : g ∈ symmetries c d) : ¬ 2 ∣ orderOf g ∧ ¬ 3 ∣ orderOf g := by
  have pos : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have power := fun k : ℕ => (symmetries c d).pow_mem hg k
  exact ⟨fun h => order_ne_two (power _).1 (orderOf_pow_orderOf_div pos h),
    fun h => order_ne_three (power _).2 (orderOf_pow_orderOf_div pos h)⟩

/-- Step 3. A bijection `g ≠ 1` of six elements whose order is not divisible by `2` or `3` leaves one
element `z` in place and turns the five others in a circle. -/
lemma circle_of_five (hS : Nat.card S = 6) {g : Equiv.Perm S} (ne : g ≠ 1)
    (h2 : ¬ 2 ∣ orderOf g) (h3 : ¬ 3 ∣ orderOf g) :
    ∃ z, g z = z ∧ ∀ x y, x ≠ z → y ≠ z → ∃ i : ℤ, (g ^ i) x = y := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite S
  have hF : Fintype.card S = 6 := by rw [← Nat.card_eq_fintype_card, hS]
  have sum := g.sum_cycleType
  have le : g.supportFinset.card ≤ 6 := hF ▸ Finset.card_le_univ _
  -- every circle has five elements
  have five : ∀ n ∈ g.cycleType, n = 5 := fun n hn => by
    have two_le := Equiv.Perm.two_le_of_mem_cycleType hn
    have le_sum := Multiset.le_sum_of_mem hn
    have dvd := Equiv.Perm.dvd_of_mem_cycleType hn
    have n2 : ¬ 2 ∣ n := fun h => h2 (h.trans dvd)
    have n3 : ¬ 3 ∣ n := fun h => h3 (h.trans dvd)
    omega
  -- so there is only one
  have rep := Multiset.eq_replicate_of_mem five
  have pos : g.cycleType.card ≠ 0 := fun h => ne (Equiv.Perm.card_cycleType_eq_zero.mp h)
  rw [rep, Multiset.sum_replicate, smul_eq_mul] at sum
  have one : g.cycleType.card = 1 := by omega
  have cyc : g.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp one
  have out : (g.supportFinsetᶜ).card = 1 := by rw [Finset.card_compl, hF]; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp out
  have mem : ∀ x, g x = x ↔ x = z := fun x => by
    have h := Finset.ext_iff.mp hz x
    rwa [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, not_not, Finset.mem_singleton] at h
  exact ⟨z, (mem z).mpr rfl, fun x y hx hy =>
    cyc.sameCycle (fun h => hx ((mem x).mp h)) (fun h => hy ((mem y).mp h))⟩

/-- The number of pairs without `z` from which `x` is chosen. -/
noncomputable def among (c : Choices 2 S) (z x : S) : ℕ := Nat.card {P // z ∉ P.1 ∧ (c P).1 = x}

/-- A bijection that respects the choices and leaves `z` in place respects these numbers. -/
lemma among_carried {c : Choices 2 S} {g : S ≃ S} (hg : Carries g c c) {z : S} (hz : g z = z)
    (x : S) : among c z (g x) = among c z x := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv
    ⟨image g, image g.symm, fun P => by simpa using image_symm g.symm P, image_symm g⟩ fun P => ?_)
  change _ ↔ z ∉ (image g P).1 ∧ (c (image g P)).1 = g x
  rw [hg P, g.injective.eq_iff]
  nth_rw 2 [← hz]
  rw [mem_image]

/-- A pair that contains `z` is `{z, y}` for some `y ≠ z`. -/
lemma pair_with [DecidableEq S] {z : S} (P : {P : Finset S // P.card = 2}) (hz : z ∈ P.1) :
    ∃ y, y ≠ z ∧ P.1 = {z, y} := by
  obtain ⟨a, b, ne, e⟩ := Finset.card_eq_two.mp P.2
  rw [e, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨b, ne.symm, e⟩
  · exact ⟨a, ne, e.trans (Finset.pair_comm _ _)⟩

/-- Six elements have ten pairs without `z` and five pairs with `z`. -/
lemma count_pairs [Fintype S] [DecidableEq S] (hF : Fintype.card S = 6) (z : S) :
    (Finset.univ.filter fun P : {P : Finset S // P.card = 2} => z ∉ P.1).card = 10 ∧
    (Finset.univ.filter fun P : {P : Finset S // P.card = 2} => z ∈ P.1).card = 5 := by
  have ten : (Finset.univ.filter fun P : {P : Finset S // P.card = 2} => z ∉ P.1).card = 10 := by
    have e : (Finset.univ.filter fun P : {P : Finset S // P.card = 2} => z ∉ P.1).map
        (Function.Embedding.subtype _) = Finset.powersetCard 2 {z}ᶜ := by
      ext P
      simp [Finset.mem_powersetCard, and_comm]
    rw [← Finset.card_map (Function.Embedding.subtype _), e, Finset.card_powersetCard,
      Finset.card_compl, hF, Finset.card_singleton]
    rfl
  have all : Fintype.card {P : Finset S // P.card = 2} = 15 := by
    rw [Fintype.card_finset_len, hF]
    rfl
  have split := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {P : Finset S // P.card = 2})) (fun P => z ∈ P.1)
  rw [Finset.card_univ, all] at split
  exact ⟨ten, by omega⟩

/-- Step 3. If the bijections that respect the choices leave `z` in place and carry each of the five
others to each other one, then `z` is chosen from all five of its pairs or from none. -/
lemma votes_centre (hS : Nat.card S = 6) {c : Choices 2 S} {z : S}
    (turn : ∀ x y, x ≠ z → y ≠ z → ∃ k : S ≃ S, Carries k c c ∧ k z = z ∧ k x = y) :
    votes c z = 0 ∨ votes c z = 5 := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite S
  have hF : Fintype.card S = 6 := by rw [← Nat.card_eq_fintype_card, hS]
  rw [votes, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : ∃ P, (c P).1 = z
  · right
    obtain ⟨P, hP⟩ := h
    rw [← (count_pairs hF z).2]
    congr 1
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun e => by simpa only [e] using (c Q).2, fun hQ => ?_⟩
    obtain ⟨x, hx, eP⟩ := pair_with P (z := z) (by simpa only [hP] using (c P).2)
    obtain ⟨y, hy, eQ⟩ := pair_with Q hQ
    obtain ⟨k, hk, kz, kx⟩ := turn x y hx hy
    have e : image k P = Q := Subtype.ext (by simp [image, eP, eQ, kz, kx])
    rw [← e, hk P, hP, kz]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun P _ hP => h ⟨P, hP⟩

/-- Step 3. In the same situation each of the five others has two votes from the ten pairs among them,
and one more or none from the pair with `z`. -/
lemma votes_circle (hS : Nat.card S = 6) {c : Choices 2 S} {z : S}
    (turn : ∀ x y, x ≠ z → y ≠ z → ∃ k : S ≃ S, Carries k c c ∧ k z = z ∧ k x = y)
    {x : S} (hx : x ≠ z) : votes c x = 2 ∨ votes c x = 3 := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite S
  have hF : Fintype.card S = 6 := by rw [← Nat.card_eq_fintype_card, hS]
  have among_eq : ∀ y, among c z y =
      ((Finset.univ.filter fun P => z ∉ P.1).filter fun P => (c P).1 = y).card := fun y => by
    rw [among, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  -- the ten pairs among the five give each of them the same number of votes
  have two : among c z x = 2 := by
    have sum := Finset.card_eq_sum_card_fiberwise (f := fun P => (c P).1)
      (s := Finset.univ.filter fun P => z ∉ P.1) (t := {z}ᶜ) (fun P hP => by
        have hP : z ∉ P.1 := by simpa using hP
        have : (c P).1 ≠ z := fun e => hP (by simpa only [e] using (c P).2)
        simpa using this)
    have same : ∀ y ∈ ({z}ᶜ : Finset S),
        ((Finset.univ.filter fun P => z ∉ P.1).filter fun P => (c P).1 = y).card = among c z x :=
      fun y hy => by
        obtain ⟨k, hk, kz, kx⟩ := turn x y hx (by simpa using hy)
        rw [← among_eq, ← kx, among_carried hk kz]
    rw [(count_pairs hF z).1, Finset.sum_congr rfl same, Finset.sum_const, Finset.card_compl, hF,
      Finset.card_singleton, smul_eq_mul] at sum
    omega
  -- the pair with `z`
  have one : ((Finset.univ.filter fun P => (c P).1 = x).filter fun P => z ∈ P.1).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun P hP Q hQ => ?_
    have is : ∀ R, R ∈ (Finset.univ.filter fun P => (c P).1 = x).filter (fun P => z ∈ P.1) →
        R.1 = {z, x} := fun R hR => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      obtain ⟨y, -, e⟩ := pair_with R hR.2
      have mem := (c R).2
      rw [hR.1, e, Finset.mem_insert, Finset.mem_singleton] at mem
      rw [e, mem.resolve_left hx]
    exact Subtype.ext ((is P hP).trans (is Q hQ).symm)
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun P => (c P).1 = x) (fun P => z ∈ P.1)
  rw [among_eq, Finset.filter_comm] at two
  rw [votes, Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- Step 3, part (b). The bijections that respect all choices have a common fixed element. -/
theorem common_fixed (hS : Nat.card S = 6) (c : Choices 2 S) (d : Choices 3 S) :
    ∃ x, ∀ g : S ≃ S, Carries g c c → Carries g d d → g x = x := by
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  by_cases only : ∀ g ∈ symmetries c d, g = 1
  · -- only the identity respects all choices
    obtain ⟨x⟩ : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
    exact ⟨x, fun g hc hd => by rw [only g ⟨hc, hd⟩]; rfl⟩
  · push Not at only
    obtain ⟨g, hg, ne⟩ := only
    obtain ⟨z, hz, circle⟩ := circle_of_five hS ne (order_not_dvd hg).1 (order_not_dvd hg).2
    have turn : ∀ x y, x ≠ z → y ≠ z → ∃ k : S ≃ S, Carries k c c ∧ k z = z ∧ k x = y :=
      fun x y hx hy => by
        obtain ⟨i, hi⟩ := circle x y hx hy
        exact ⟨g ^ i, ((symmetries c d).zpow_mem hg i).1, Function.IsFixedPt.perm_zpow hz i, hi⟩
    -- `z` is the only element with `0` or `5` votes
    refine ⟨z, fun k hc _ => ?_⟩
    by_contra move
    have same : votes c (k z) = votes c z := FairRule.votes_carried hc z
    have centre := votes_centre hS turn
    have others := votes_circle hS turn move
    omega

end Symmetries

/-! ### Step 4: choose once for every type -/

/-- A system of choices from all pairs and all triples. -/
abbrev System (S : Type u) : Type u := Choices 2 S × Choices 3 S

/-- The bijection `g` carries one system to another. -/
def Takes {S : Type u} {T : Type v} (g : S ≃ T) (s : System S) (t : System T) : Prop :=
  Carries g s.1 t.1 ∧ Carries g s.2 t.2

/-- Two systems on `{0, …, 5}` have the same type if a bijection carries one to the other. -/
def types : Setoid (System (Fin 6)) where
  r s t := ∃ g : Fin 6 ≃ Fin 6, Takes g s t
  iseqv := ⟨fun s => ⟨_, Carries.refl s.1, Carries.refl s.2⟩,
    fun ⟨g, h⟩ => ⟨g.symm, h.1.symm, h.2.symm⟩,
    fun ⟨g, h⟩ ⟨k, h'⟩ => ⟨g.trans k, h.1.trans h'.1, h.2.trans h'.2⟩⟩

/-- Finitely many choices: for each type one system of this type and an element fixed by all its
symmetries. -/
lemma chosen_types : ∃ r : Quotient types → System (Fin 6) × Fin 6,
    ∀ t, Quotient.mk types (r t).1 = t ∧ ∀ g : Fin 6 ≃ Fin 6, Takes g (r t).1 (r t).1 →
      g (r t).2 = (r t).2 := by
  refine First.W1Maps.InheritedChoice.finite_choice
    (fun t => {p : System (Fin 6) × Fin 6 | Quotient.mk types p.1 = t ∧
      ∀ g : Fin 6 ≃ Fin 6, Takes g p.1 p.1 → g p.2 = p.2}) fun t => ?_
  obtain ⟨s, rfl⟩ := Quotient.exists_rep t
  obtain ⟨x, hx⟩ := common_fixed (Nat.card_fin 6) s.1 s.2
  exact ⟨(s, x), rfl, fun g hg => hx g hg.1 hg.2⟩

/-- The rule. A system on a set with six elements names exactly one element: a bijection carries the
chosen system of its type to it, and the fixed element goes to the element named. -/
lemma named_once {S : Type u} (hS : Nat.card S = 6) (s : System S)
    (r : Quotient types → System (Fin 6) × Fin 6)
    (hr : ∀ t, Quotient.mk types (r t).1 = t ∧ ∀ g : Fin 6 ≃ Fin 6, Takes g (r t).1 (r t).1 →
      g (r t).2 = (r t).2) :
    ∃! x, ∃ t, ∃ g : Fin 6 ≃ S, Takes g (r t).1 s ∧ g (r t).2 = x := by
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  let h : Fin 6 ≃ S := (Finite.equivFinOfCardEq hS).symm
  obtain ⟨a, ha⟩ := exists_carried h.symm s.1
  obtain ⟨b, hb⟩ := exists_carried h.symm s.2
  let t := Quotient.mk types (a, b)
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 ≃ Fin 6, Takes g (r t).1 (a, b) := Quotient.exact (hr t).1
  refine ⟨_, ⟨t, g.trans h, ⟨hg.1.trans ha.symm, hg.2.trans hb.symm⟩, rfl⟩, ?_⟩
  rintro _ ⟨t', g', hg', rfl⟩
  -- both systems have the type of `s`
  have ht : t' = t := by
    rw [← (hr t').1]
    exact Quotient.sound ⟨g'.trans h.symm, hg'.1.trans ha, hg'.2.trans hb⟩
  subst ht
  -- two such bijections differ by a symmetry
  have := (hr t).2 (g'.trans (g.trans h).symm)
    ⟨hg'.1.trans (hg.1.trans ha.symm).symm, hg'.2.trans (hg.2.trans hb.symm).symm⟩
  exact (Equiv.symm_apply_eq _).mp this

/-- Step 4, part (c). -/
theorem six_of_two_three (h2 : Choose.{u} 2) (h3 : Choose.{u} 3) : Choose.{u} 6 := by
  intro I X hX
  obtain ⟨r, hr⟩ := chosen_types
  obtain ⟨c⟩ := choices_of_family h2 X
  obtain ⟨d⟩ := choices_of_family h3 X
  exact ⟨fun i => (named_once (hX i) (c i, d i) r hr).choose⟩

/-- `x.set.choice.six.solution`. (a) Choices from the triples of four elements give no fair rule. (b)
In a set with six elements the bijections that respect given choices from all pairs and all triples
have a common fixed element. (c) Choices from sets with two and with three elements give choices from
sets with six elements. -/
theorem six :
    ¬ HasFairRule.{u} 3 4 ∧
    (∀ S : Type u, Nat.card S = 6 → ∀ (c : Choices 2 S) (d : Choices 3 S),
      ∃ x, ∀ g : S ≃ S, Carries g c c → Carries g d d → g x = x) ∧
    (Choose.{u} 2 → Choose.{u} 3 → Choose.{u} 6) :=
  ⟨no_rule, fun _ hS c d => common_fixed hS c d, six_of_two_three⟩

end Arche.Lessons.Next.N8Choice.Six
