import Arche.Lessons.First.W1Maps.InheritedChoice
import Arche.Lessons.Next.N8Choice.SmallSets
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! `x.set.choice.six.solution`: no symmetry of order two or three. -/

namespace Arche.Lessons.Next.N8Choice.Six

open SmallSets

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

/-- The bijections that respect all choices from pairs and triples form a group `H`. -/
def symmetries (c : Choices 2 S) (d : Choices 3 S) : Subgroup (Equiv.Perm S) where
  carrier := {g | Carries g c c ∧ Carries g d d}
  one_mem' := ⟨Carries.refl c, Carries.refl d⟩
  mul_mem' := fun ha hb => ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
  inv_mem' := fun ha => ⟨ha.1.symm, ha.2.symm⟩

/-- Step 3. `H` has `1` or `5` elements. -/
lemma one_or_five (hS : Nat.card S = 6) (c : Choices 2 S) (d : Choices 3 S) :
    Nat.card (symmetries c d) = 1 ∨ Nat.card (symmetries c d) = 5 := by
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have dvd : Nat.card (symmetries c d) ∣ 720 := by
    have h := (symmetries c d).card_subgroup_dvd_card
    rwa [Nat.card_perm, hS] at h
  have two : ¬ 2 ∣ Nat.card (symmetries c d) := fun h => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h
    exact order_ne_two g.2.1 ((Subgroup.orderOf_coe g).trans hg)
  have three : ¬ 3 ∣ Nat.card (symmetries c d) := fun h => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h
    exact order_ne_three g.2.2 ((Subgroup.orderOf_coe g).trans hg)
  -- `720 = 2⁴ · 3² · 5`
  have h5 : Nat.card (symmetries c d) ∣ 5 := by
    have c2 : Nat.Coprime (Nat.card (symmetries c d)) (2 ^ 4) :=
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr two).symm).pow_right 4
    have c3 : Nat.Coprime (Nat.card (symmetries c d)) (3 ^ 2) :=
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr three).symm).pow_right 2
    have : Nat.card (symmetries c d) ∣ 2 ^ 4 * (3 ^ 2 * 5) := by simpa using dvd
    exact c3.dvd_of_dvd_mul_left (c2.dvd_of_dvd_mul_left this)
  exact (Nat.dvd_prime Nat.prime_five).mp h5

/-- A bijection of order `5` of a set with six elements is a circle of five, and it leaves the sixth
element in place. -/
lemma order_five_fixes (hS : Nat.card S = 6) (g : Equiv.Perm S) (hg : orderOf g = 5) :
    ∃ x, g x = x := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite S
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (σ := g) (by rw [hg]; exact Nat.prime_five)
  have size : g.supportFinset.card = (m + 1) * 5 := by
    rw [← Equiv.Perm.sum_cycleType, hm, Multiset.sum_replicate, hg, smul_eq_mul]
  have le : g.supportFinset.card ≤ 6 := by
    rw [← hS, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have five : g.supportFinset.card = 5 := by omega
  by_contra! all
  have : g.supportFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_supportFinset_iff.mpr (all x)
  rw [this, Finset.card_univ, ← Nat.card_eq_fintype_card, hS] at five
  omega

/-- Step 3, part (b). The bijections that respect all choices have a common fixed element. -/
theorem common_fixed (hS : Nat.card S = 6) (c : Choices 2 S) (d : Choices 3 S) :
    ∃ x, ∀ g : S ≃ S, Carries g c c → Carries g d d → g x = x := by
  rcases one_or_five hS c d with h | h
  · have : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨x⟩ := this
    refine ⟨x, fun g hc hd => ?_⟩
    have := (Subgroup.card_eq_one.mp h).le (show g ∈ symmetries c d from ⟨hc, hd⟩)
    rw [Subgroup.mem_bot.mp this]
    rfl
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := symmetries c d) 5 (by rw [h])
    obtain ⟨x, hx⟩ := order_five_fixes hS g.1 ((Subgroup.orderOf_coe g).trans hg)
    refine ⟨x, fun k hc hd => ?_⟩
    -- `H` consists of the powers of `g`
    have : (⟨k, hc, hd⟩ : symmetries c d) ∈ Subgroup.zpowers g :=
      mem_zpowers_of_prime_card h (by
        rintro rfl
        simp at hg)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp this
    have e : k = g.1 ^ m := by simpa using (congrArg Subtype.val hm).symm
    rw [e]
    exact Function.IsFixedPt.perm_zpow hx m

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
