import Mathlib

/-!
Solutions of the exercises `x.grp.order.equivalence-and-partition.04` to `.11`.
-/

namespace Arche.Lessons.Sol.L2.B16

open scoped Pointwise
open Function

universe u v w

/-! ## Exercise 4 -/

/-- x.grp.order.equivalence-and-partition.04.solution -/
theorem ex04 {X : Type u} (r : X → X → Prop) :
    ((∀ x, r x x) → (∀ x y z, r x y → r y z → r z x) →
      (∀ x y, r x y → r y y → r y x) ∧ (∀ x y, r x y → r y x) ∧
      (∀ x y z, r x y → r y z → r z x ∧ r x z) ∧ Equivalence r) ∧
    ((∀ x y z, r x y → r y z → r z x) → ∀ x y, r y x → r x x → r x y) ∧
    (Equivalence r → (∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z ∧ r z x) ∧
    (Equivalence r ↔ (∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r z x) := by
  have main : (∀ x, r x x) → (∀ x y z, r x y → r y z → r z x) → Equivalence r := by
    intro hr hp
    have hs : ∀ x y, r x y → r y x := fun x y h => hp x y y h (hr y)
    exact ⟨hr, fun h => hs _ _ h, fun h k => hs _ _ (hp _ _ _ h k)⟩
  have conv : Equivalence r → (∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z ∧ r z x :=
    fun e => ⟨e.refl, fun _ _ _ h k => ⟨e.trans h k, e.symm (e.trans h k)⟩⟩
  refine ⟨fun hr hp => ?_, fun hp x y h k => hp y x x h k, conv,
    fun e => ⟨(conv e).1, fun x y z h k => ((conv e).2 x y z h k).2⟩, fun h => main h.1 h.2⟩
  have e := main hr hp
  exact ⟨fun x y h k => hp x y y h k, fun x y h => e.symm h,
    fun x y z h k => ⟨hp x y z h k, e.trans h k⟩, e⟩

/-! ## Exercise 5 -/

/-- x.grp.order.equivalence-and-partition.05.solution -/
theorem ex05 :
    (∀ (X : Type u) (r : X → X → Prop), (∀ x, r x x) → (∀ x y, r x y → r y x) →
      (∀ x y, r x y → r y x → x = y) → r = Eq) ∧
    (∃ r : Fin 1 → Fin 1 → Prop, (∀ x y, r x y → r y x) ∧
      (∀ x y, r x y → r y x → x = y) ∧ r ≠ Eq) ∧
    (∀ (X : Type u) (r : X → X → Prop), (∀ x y, r x y → r y x) →
      (∀ x y, r x y → r y x → x = y) → ∀ x y, r x y → x = y) ∧
    (∀ (X : Type u) [PartialOrder X] (x y : X), (x ≤ y ∧ y ≤ x) ↔ x = y) ∧
    (∀ (X : Type u) (r : X → X → Prop), (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
      Equivalence (fun x y => r x y ∧ r y x)) := by
  refine ⟨fun X r hr hs ha => ?_, ⟨fun _ _ => False, by simp, by simp, ?_⟩,
    fun X r hs ha x y h => ha x y h (hs x y h), fun X _ x y => ?_, fun X r hr ht => ?_⟩
  · funext x y
    exact propext ⟨fun h => ha x y h (hs x y h), fun h => h ▸ hr x⟩
  · intro h
    have : (fun _ _ : Fin 1 => False) 0 0 := by rw [h]
    exact this
  · exact ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_refl _, le_refl _⟩⟩
  · exact ⟨fun x => ⟨hr x, hr x⟩, fun h => ⟨h.2, h.1⟩,
      fun h k => ⟨ht _ _ _ h.1 k.1, ht _ _ _ k.2 h.2⟩⟩

/-! ## Exercise 6 -/

/-- `r` has exactly the properties marked true among reflexive, symmetric, transitive. -/
def Exactly {X : Type u} (r : X → X → Prop) (a b c : Bool) : Prop :=
  ((∀ x, r x x) ↔ a = true) ∧ ((∀ x y, r x y → r y x) ↔ b = true) ∧
    ((∀ x y z, r x y → r y z → r x z) ↔ c = true)

/-- `w` is a witness on `m` points, and no finite set with fewer points carries one. -/
def Smallest (m : ℕ) (w : Fin m → Fin m → Prop) (a b c : Bool) : Prop :=
  Exactly w a b c ∧
    ∀ (X : Type u) [Finite X] (r : X → X → Prop), Exactly r a b c → m ≤ Nat.card X

lemma card_zero_all {X : Type u} [Finite X] (h : Nat.card X = 0) (r : X → X → Prop) :
    (∀ x, r x x) ∧ (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z) := by
  have : IsEmpty X := (Nat.card_eq_zero.1 h).resolve_right (not_infinite_iff_finite.2 inferInstance)
  exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

lemma card_one_ST {X : Type u} (h : Nat.card X = 1) (r : X → X → Prop) :
    (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z) := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  refine ⟨fun x y k => ?_, fun x y z k _ => ?_⟩
  · rw [Subsingleton.elim y x] at k ⊢; exact k
  · rwa [Subsingleton.elim z y]

lemma card_two_notT {X : Type u} (h : Nat.card X = 2) (r : X → X → Prop)
    (hT : ¬ ∀ x y z, r x y → r y z → r x z) :
    (∀ x y, r x y → r y x) ∧ ¬ ∀ x, r x x := by
  push Not at hT
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hT
  have h1 : a ≠ b := fun e => hac (e ▸ hbc)
  have h2 : b ≠ c := fun e => hac (e ▸ hab)
  obtain ⟨p, q, _, huniv⟩ := Nat.card_eq_two_iff.1 h
  have mem : ∀ x : X, x = p ∨ x = q := fun x => by
    have : x ∈ ({p, q} : Set X) := by rw [huniv]; trivial
    simpa using this
  have two : ∀ x y z : X, x ≠ y → y ≠ z → x = z := by
    intro x y z hxy hyz
    rcases mem x with rfl | rfl <;> rcases mem y with rfl | rfl <;>
      rcases mem z with rfl | rfl <;> first | rfl | exact absurd rfl hxy | exact absurd rfl hyz
  have hca : a = c := two a b c h1 h2
  subst hca
  refine ⟨fun x y k => ?_, fun hr => hac (hr a)⟩
  by_cases e : x = y
  · subst e; exact k
  have : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    by_cases hx : x = a
    · exact Or.inl ⟨hx, two y a b (fun hy => e (hx.trans hy.symm)) h1⟩
    · have hxb : x = b := two x a b hx h1
      exact Or.inr ⟨hxb, two y b a (fun hy => e (hxb.trans hy.symm)) h1.symm⟩
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbc
  · exact hab

set_option synthInstance.maxSize 2000 in
/-- x.grp.order.equivalence-and-partition.06.solution -/
theorem ex06 :
    Smallest.{u} 0 (fun _ _ => False) true true true ∧
    Smallest.{u} 1 (fun _ _ => False) false true true ∧
    Smallest.{u} 2 (fun x y => x = y ∨ (x = 0 ∧ y = 1)) true false true ∧
    Smallest.{u} 2 (fun x y => x = 0 ∧ y = 1) false false true ∧
    Smallest.{u} 2 (fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) false true false ∧
    Smallest.{u} 3 (fun x y => x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) true true false ∧
    Smallest.{u} 3 (fun x y => x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) true false false ∧
    Smallest.{u} 3 (fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) false false false ∧
    (∀ r s : Fin 0 → Fin 0 → Prop, r = s) ∧
    (∀ r : Fin 1 → Fin 1 → Prop, r = (fun _ _ => False) ∨ r = (fun _ _ => True)) ∧
    Exactly (X := Fin 1) (fun _ _ => True) true true true ∧
    (∀ r : Fin 2 → Fin 2 → Prop, (¬ ∀ x y z, r x y → r y z → r x z) →
      (∀ x y, r x y → r y x) ∧ ¬ ∀ x, r x x) := by
  have low0 : ∀ (X : Type u) [Finite X] (r : X → X → Prop) (a b c : Bool), Exactly r a b c →
      (a = false ∨ b = false ∨ c = false) → 1 ≤ Nat.card X := by
    intro X _ r a b c ⟨ha, hb, hc⟩ hf
    by_contra h
    have := card_zero_all (by omega : Nat.card X = 0) r
    rcases hf with rfl | rfl | rfl
    · simpa using ha.1 this.1
    · simpa using hb.1 this.2.1
    · simpa using hc.1 this.2.2
  have low1 : ∀ (X : Type u) [Finite X] (r : X → X → Prop) (a b c : Bool), Exactly r a b c →
      (b = false ∨ c = false) → 2 ≤ Nat.card X := by
    intro X _ r a b c h hf
    have h1 := low0 X r a b c h (Or.inr hf)
    by_contra hlt
    have := card_one_ST (by omega : Nat.card X = 1) r
    rcases hf with rfl | rfl
    · simpa using h.2.1.1 this.1
    · simpa using h.2.2.1 this.2
  have low2 : ∀ (X : Type u) [Finite X] (r : X → X → Prop) (a b c : Bool), Exactly r a b c →
      c = false → (a = true ∨ b = false) → 3 ≤ Nat.card X := by
    intro X _ r a b c h hc hab
    have h1 := low1 X r a b c h (Or.inr hc)
    by_contra hlt
    have hT : ¬ ∀ x y z, r x y → r y z → r x z := fun t => by
      have := h.2.2.1 t; rw [hc] at this; cases this
    have := card_two_notT (by omega : Nat.card X = 2) r hT
    rcases hab with rfl | rfl
    · exact this.2 (h.1.2 rfl)
    · simpa using h.2.1.1 this.1
  refine ⟨⟨?_, fun X _ r _ => Nat.zero_le _⟩,
    ⟨?_, fun X _ r h => low0 X r _ _ _ h (by simp)⟩,
    ⟨?_, fun X _ r h => low1 X r _ _ _ h (by simp)⟩,
    ⟨?_, fun X _ r h => low1 X r _ _ _ h (by simp)⟩,
    ⟨?_, fun X _ r h => low1 X r _ _ _ h (by simp)⟩,
    ⟨?_, fun X _ r h => low2 X r _ _ _ h rfl (by simp)⟩,
    ⟨?_, fun X _ r h => low2 X r _ _ _ h rfl (by simp)⟩,
    ⟨?_, fun X _ r h => low2 X r _ _ _ h rfl (by simp)⟩,
    fun r s => funext fun x => x.elim0, fun r => ?_, ?_,
    fun r h => card_two_notT (by simp) r h⟩
  rotate_left 8
  · by_cases h : r 0 0
    · right
      funext x y
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      exact propext ⟨fun _ => trivial, fun _ => h⟩
    · left
      funext x y
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      exact propext ⟨h, False.elim⟩
  · simp [Exactly]
  all_goals
    simp only [Exactly, Bool.false_eq_true, iff_true, iff_false]
    decide

/-! ## Exercise 7 -/

/-- Setoids on `Option X`: the other members of the block of `none`, and a setoid on the rest. -/
noncomputable def optionSetoidEquiv (X : Type u) [Fintype X] [DecidableEq X] :
    Setoid (Option X) ≃ Σ S : Finset X, Setoid {x : X // x ∉ S} := by
  classical
  refine Equiv.ofBijective (fun s => ⟨Finset.univ.filter (fun x => s (some x) none),
    s.comap (fun x => some x.1)⟩) ⟨?_, ?_⟩
  · intro s t h
    have hmem : ∀ x : X, s (some x) none ↔ t (some x) none := by
      intro x
      have := congrArg (fun p => x ∈ p.1) h
      simpa using this
    have hcom : ∀ (x y : X), ¬ s (some x) none → ¬ s (some y) none →
        (s (some x) (some y) ↔ t (some x) (some y)) := by
      intro x y hx hy
      have key : ∀ (p q : Σ S : Finset X, Setoid {x : X // x ∉ S}), p = q →
          ∀ (a b : X) (ha : a ∉ p.1) (hb : b ∉ p.1) (ha' : a ∉ q.1) (hb' : b ∉ q.1),
          (p.2 ⟨a, ha⟩ ⟨b, hb⟩ ↔ q.2 ⟨a, ha'⟩ ⟨b, hb'⟩) := by
        rintro p q rfl a b _ _ _ _; exact Iff.rfl
      exact key _ _ h x y (by simpa using hx) (by simpa using hy)
        (by simpa [← hmem] using hx) (by simpa [← hmem] using hy)
    have some_some : ∀ x y : X, s (some x) (some y) ↔ t (some x) (some y) := by
      intro x y
      by_cases hx : s (some x) none
      · have hx' := (hmem x).1 hx
        constructor
        · intro k
          have hy : s (some y) none := s.trans' (s.symm' k) hx
          exact t.trans' hx' (t.symm' ((hmem y).1 hy))
        · intro k
          have hy : t (some y) none := t.trans' (t.symm' k) hx'
          exact s.trans' hx (s.symm' ((hmem y).2 hy))
      · by_cases hy : s (some y) none
        · constructor
          · intro k; exact absurd (s.trans' k hy) hx
          · intro k
            exact absurd ((hmem x).2 (t.trans' k ((hmem y).1 hy))) hx
        · exact hcom x y hx hy
    ext a b
    rcases a with _ | x <;> rcases b with _ | y
    · exact ⟨fun _ => t.refl' _, fun _ => s.refl' _⟩
    · exact ⟨fun k => t.symm' ((hmem y).1 (s.symm' k)),
        fun k => s.symm' ((hmem y).2 (t.symm' k))⟩
    · exact hmem x
    · exact some_some x y
  · rintro ⟨S, r⟩
    let f : Option X → Option (Quotient r) := fun a =>
      a.elim none (fun x => if h : x ∈ S then none else some (Quotient.mk r ⟨x, h⟩))
    have hS : (Finset.univ.filter (fun x => Setoid.ker f (some x) none)) = S := by
      ext x
      simp [Setoid.ker_def, f]
    refine ⟨Setoid.ker f, ?_⟩
    have key : ∀ (T : Finset X), T = S → ∀ (t : Setoid {x // x ∉ T}),
        (∀ (a b : X) (ha : a ∉ T) (hb : b ∉ T) (ha' : a ∉ S) (hb' : b ∉ S),
          (t ⟨a, ha⟩ ⟨b, hb⟩ ↔ r ⟨a, ha'⟩ ⟨b, hb'⟩)) →
        (⟨T, t⟩ : Σ S : Finset X, Setoid {x // x ∉ S}) = ⟨S, r⟩ := by
      rintro T rfl t ht
      have : t = r := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        exact ht a b ha hb ha hb
      rw [this]
    refine key _ hS _ (fun a b _ _ ha' hb' => ?_)
    change f (some a) = f (some b) ↔ _
    simp only [f, Option.elim_some, dif_neg ha', dif_neg hb', Option.some.injEq]
    exact Quotient.eq

lemma card_setoid_congr {X : Type u} {Y : Type v} (e : X ≃ Y) :
    Nat.card (Setoid X) = Nat.card (Setoid Y) := by
  refine Nat.card_congr ⟨fun s => s.comap e.symm, fun s => s.comap e, fun s => ?_, fun s => ?_⟩
  · ext a b; simp [Setoid.comap_rel]
  · ext a b; simp [Setoid.comap_rel]

lemma card_setoid_option (X : Type u) [Fintype X] [DecidableEq X]
    (B : ℕ → ℕ) (hB : ∀ S : Finset X, Nat.card (Setoid {x : X // x ∉ S}) = B (Fintype.card X - S.card)) :
    Nat.card (Setoid (Option X)) =
      ∑ j ∈ Finset.range (Fintype.card X + 1), (Fintype.card X).choose j * B (Fintype.card X - j) := by
  have : ∀ S : Finset X, Finite (Setoid {x : X // x ∉ S}) := fun S =>
    Finite.of_injective (fun s => s.r) (fun a b h => by
      ext x y; exact iff_of_eq (congrFun (congrFun h x) y))
  rw [Nat.card_congr (optionSetoidEquiv X), Nat.card_sigma]
  simp_rw [hB]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun j => B (Fintype.card X - j))]
  simp

lemma card_setoid_bell : ∀ (n : ℕ) (X : Type) [Fintype X], Fintype.card X = n →
    Nat.card (Setoid X) = Nat.bell n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ hX
    classical
    cases n with
    | zero =>
      have : IsEmpty X := Fintype.card_eq_zero_iff.1 hX
      have : Subsingleton (Setoid X) := ⟨fun a b => Setoid.ext fun x => isEmptyElim x⟩
      rw [Nat.bell_zero]
      exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨⊥⟩⟩
    | succ n =>
      have e : X ≃ Option (Fin n) := Fintype.equivOfCardEq (by simp [hX])
      rw [card_setoid_congr e, card_setoid_option (Fin n) Nat.bell (fun S => by
        rw [Fintype.card_fin]
        refine ih (n - S.card) (by omega) _ ?_
        rw [Fintype.card_subtype_compl]; simp), Fintype.card_fin, Nat.bell_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * Nat.bell j)]

/-- The multiset of the sizes of the classes. -/
noncomputable def sizes {X : Type} [Finite X] (s : Setoid X) : Multiset ℕ := by
  classical
  have := Fintype.ofFinite (Quotient s)
  exact (Finset.univ : Finset (Quotient s)).val.map
    (fun q => Nat.card {x : X // Quotient.mk s x = q})

lemma sizes_eq {X : Type} [Finite X] (s : Setoid X) [Fintype (Quotient s)] :
    sizes s = (Finset.univ : Finset (Quotient s)).val.map
      (fun q => Nat.card {x : X // Quotient.mk s x = q}) := by
  unfold sizes
  congr!

lemma sizes_ker {X : Type} [Finite X] {I : Type} [Fintype I] (f : X → I) (hf : Surjective f) :
    sizes (Setoid.ker f) = (Finset.univ : Finset I).val.map (fun i => Nat.card {x // f x = i}) := by
  classical
  let e : Quotient (Setoid.ker f) ≃ I := Setoid.quotientKerEquivOfSurjective f hf
  have := Fintype.ofEquiv I e.symm
  rw [sizes_eq, ← Finset.univ_map_equiv_to_embedding e.symm, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl (fun i _ => ?_)
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun x => ?_))
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  change Quotient.mk (Setoid.ker f) x = e.symm i ↔ f x = i
  rw [← e.injective.eq_iff, hi]
  rfl

lemma exists_sizes (n : ℕ) (K : Multiset ℕ) (h0 : 0 ∉ K) (hs : K.sum = n) :
    ∃ s : Setoid (Fin n), sizes s = K := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = K := ⟨K.toList, K.coe_toList⟩
  have hl : ∑ i : Fin l.length, l[i.1] = n := by
    rw [Fin.sum_univ_getElem]; simpa using hs
  have e : Fin n ≃ Σ i : Fin l.length, Fin l[i.1] :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simp [← hl])
  have hsurj : Surjective (fun x => (e x).1) := by
    intro i
    have : l[i.1] ≠ 0 := fun h => h0 (by
      rw [Multiset.mem_coe, ← h]; exact List.getElem_mem _)
    refine ⟨e.symm ⟨i, ⟨0, Nat.pos_of_ne_zero this⟩⟩, by simp⟩
  refine ⟨Setoid.ker (fun x => (e x).1), ?_⟩
  rw [sizes_ker _ hsurj]
  have : ∀ i, Nat.card {x // (e x).1 = i} = l[i.1] := by
    intro i
    rw [Nat.card_congr ((e.subtypeEquiv (q := fun p => p.1 = i) (fun _ => Iff.rfl)).trans
      (Equiv.sigmaSubtype i))]
    · simp
  simp_rw [this]
  rw [Fin.univ_val_map]
  exact congrArg _ (List.ofFn_getElem)

lemma card_perm_fibres {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (f : X → I) :
    Nat.card {g : Equiv.Perm X // f ∘ g = f} = ∏ i, (Nat.card {x // f x = i}).factorial := by
  rw [Nat.card_eq_fintype_card, DomMulAct.stabilizer_card f]
  simp [Nat.card_eq_fintype_card]

lemma prod_fibres_count {I : Type} [Fintype I] (a : I → ℕ) (K : Multiset ℕ)
    (hK : (Finset.univ : Finset I).val.map a = K) :
    Nat.card {g : Equiv.Perm I // a ∘ g = a} = ∏ j ∈ K.toFinset, (K.count j).factorial := by
  classical
  let a' : I → K.toFinset := fun i => ⟨a i, by rw [Multiset.mem_toFinset, ← hK]; simp⟩
  have : Nat.card {g : Equiv.Perm I // a ∘ g = a} = Nat.card {g : Equiv.Perm I // a' ∘ g = a'} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
      simp [funext_iff, a', Subtype.ext_iff]))
  rw [this, card_perm_fibres, ← Finset.prod_coe_sort K.toFinset (fun j => (K.count j).factorial)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1
  have h := congrArg (Multiset.count (j : ℕ)) hK
  rw [Multiset.count_map] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change _ = (Finset.univ.filter (fun i => (j : ℕ) = a i)).card
  congr 1
  ext i
  simp [a', Subtype.ext_iff, eq_comm]

lemma card_stab {X : Type} [Fintype X] [DecidableEq X] (s : Setoid X) :
    Nat.card {g : Equiv.Perm X // s.comap g = s} =
      ((sizes s).map Nat.factorial).prod *
        ∏ j ∈ (sizes s).toFinset, ((sizes s).count j).factorial := by
  classical
  let π : X → Quotient s := Quotient.mk s
  let a : Quotient s → ℕ := fun q => Nat.card {x // π x = q}
  have hsz : sizes s = Finset.univ.val.map a := sizes_eq s
  have hπ : ∀ x y, π x = π y ↔ s x y := fun x y => Quotient.eq
  have hsurj : Surjective π := Quotient.mk_surjective
  -- every stabilising permutation induces a permutation of the classes
  have ex : ∀ g : {g : Equiv.Perm X // s.comap g = s},
      ∃ σ : {σ : Equiv.Perm (Quotient s) // a ∘ σ = a}, π ∘ g.1 = σ.1 ∘ π := by
    rintro ⟨g, hg⟩
    have hg' : ∀ x y, s (g x) (g y) ↔ s x y := fun x y => by
      conv_rhs => rw [← hg]
      exact Iff.rfl
    let σf : Quotient s → Quotient s := Quotient.map g (fun x y h => (hg' x y).2 h)
    have inj : Injective σf := by
      intro p q
      induction p using Quotient.ind with | _ x => ?_
      induction q using Quotient.ind with | _ y => ?_
      intro h
      exact Quotient.sound ((hg' x y).1 (Quotient.exact h))
    let σ : Equiv.Perm (Quotient s) := Equiv.ofBijective σf inj.bijective_of_finite
    refine ⟨⟨σ, funext fun q => ?_⟩, rfl⟩
    refine (Nat.card_congr (g.subtypeEquiv (p := fun x => π x = q) (q := fun x => π x = σ q)
      (fun x => ?_))).symm
    change π x = q ↔ σ (π x) = σ q
    exact σ.injective.eq_iff.symm
  choose F hF using ex
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv F).symm, Nat.card_sigma]
  have fib : ∀ σ : {σ : Equiv.Perm (Quotient s) // a ∘ σ = a},
      Nat.card {g // F g = σ} = ∏ q, (a q).factorial := by
    intro σ
    have e : ∀ q, {x // π x = q} ≃ {x // π x = σ.1 q} := fun q =>
      Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (congrFun σ.2 q).symm)
    let g₀ : Equiv.Perm X := Equiv.ofFiberEquiv (f := fun x => σ.1 (π x)) (g := π)
      (fun c => (Equiv.subtypeEquivRight (fun x =>
          σ.1.apply_eq_iff_eq_symm_apply)).trans
        ((e (σ.1.symm c)).trans (Equiv.subtypeEquivRight (fun x => by simp))))
    have h₀ : ∀ x, π (g₀ x) = σ.1 (π x) := fun x => Equiv.ofFiberEquiv_map _ x
    have char : ∀ g : Equiv.Perm X, (∀ x, π (g x) = σ.1 (π x)) ↔
        ∃ h : s.comap g = s, F ⟨g, h⟩ = σ := by
      intro g
      constructor
      · intro hg
        have h : s.comap g = s := by
          ext x y
          rw [Setoid.comap_rel, ← hπ, ← hπ, hg, hg]
          exact σ.1.injective.eq_iff
        refine ⟨h, Subtype.ext (Equiv.ext fun q => ?_)⟩
        obtain ⟨x, rfl⟩ := hsurj q
        exact (congrFun (hF ⟨g, h⟩) x).symm.trans (hg x)
      · rintro ⟨h, rfl⟩ x
        exact congrFun (hF ⟨g, h⟩) x
    have e1 : {g // F g = σ} ≃ {g : Equiv.Perm X // ∀ x, π (g x) = σ.1 (π x)} :=
      (Equiv.subtypeSubtypeEquivSubtypeExists (fun g : Equiv.Perm X => s.comap g = s)
        (fun g => F g = σ)).trans (Equiv.subtypeEquivRight (fun g => (char g).symm))
    have e2 : {g : Equiv.Perm X // π ∘ g = π} ≃
        {g : Equiv.Perm X // ∀ x, π (g x) = σ.1 (π x)} :=
      (Equiv.mulLeft g₀).subtypeEquiv (fun k => by
        constructor
        · intro hk x
          change π (g₀ (k x)) = _
          rw [h₀]; exact congrArg σ.1 (congrFun hk x)
        · intro hk
          funext x
          have := hk x
          change π (g₀ (k x)) = _ at this
          rw [h₀] at this
          exact σ.1.injective this)
    rw [Nat.card_congr (e1.trans e2.symm), card_perm_fibres]
  simp_rw [fib]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    prod_fibres_count a (sizes s) hsz.symm, smul_eq_mul, mul_comm]
  congr 1
  rw [hsz, Multiset.map_map]
  rfl

lemma count_formula (n : ℕ) (K : Multiset ℕ) (h0 : 0 ∉ K) (hs : K.sum = n) :
    Nat.card {s : Setoid (Fin n) // sizes s = K} * ((K.map Nat.factorial).prod *
      ∏ j ∈ K.toFinset, (K.count j).factorial) = n.factorial := by
  classical
  obtain ⟨s₀, h₀⟩ := exists_sizes n K h0 hs
  letI : MulAction (Equiv.Perm (Fin n))ᵐᵒᵖ (Setoid (Fin n)) :=
    { smul := fun g s => s.comap g.unop
      one_smul := fun s => Setoid.ext fun _ _ => Iff.rfl
      mul_smul := fun _ _ s => Setoid.ext fun _ _ => Iff.rfl }
  have inv : ∀ (g : Equiv.Perm (Fin n)) (s : Setoid (Fin n)), sizes (s.comap g) = sizes s := by
    intro g s
    have e : Setoid.comap g s = Setoid.ker (fun x => Quotient.mk s (g x)) := by
      ext x y
      change s (g x) (g y) ↔ Quotient.mk s (g x) = Quotient.mk s (g y)
      exact (Quotient.eq (r := s)).symm
    have := Fintype.ofFinite (Quotient s)
    rw [e, sizes_ker (fun x => Quotient.mk s (g x))
      (Quotient.mk_surjective.comp g.surjective), sizes_eq s]
    refine Multiset.map_congr rfl (fun q _ => ?_)
    exact Nat.card_congr (g.subtypeEquiv (fun _ => Iff.rfl))
  have orb : MulAction.orbit (Equiv.Perm (Fin n))ᵐᵒᵖ s₀ = {s | sizes s = K} := by
    ext s
    constructor
    · rintro ⟨g, rfl⟩
      exact (inv g.unop s₀).trans h₀
    · intro h
      have := Fintype.ofFinite (Quotient s)
      have := Fintype.ofFinite (Quotient s₀)
      let a : Quotient s → ℕ := fun q => Nat.card {x // Quotient.mk s x = q}
      let b : Quotient s₀ → ℕ := fun q => Nat.card {x // Quotient.mk s₀ x = q}
      have hab : Finset.univ.val.map a = Finset.univ.val.map b := by
        rw [← sizes_eq, ← sizes_eq, h₀]; exact h
      have cnt : ∀ c, Nat.card {q // a q = c} = Nat.card {q // b q = c} := by
        intro c
        have := congrArg (Multiset.count c) hab
        rw [Multiset.count_map, Multiset.count_map] at this
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype]
        simp only [eq_comm (b := c)]
        exact this
      let σ : Quotient s ≃ Quotient s₀ := Equiv.ofFiberEquiv (f := a) (g := b)
        (fun c => (Finite.card_eq.1 (cnt c)).some)
      have hσ : ∀ q, b (σ q) = a q := fun q => Equiv.ofFiberEquiv_map _ q
      have e : ∀ q, {x // Quotient.mk s x = q} ≃ {x // Quotient.mk s₀ x = σ q} := fun q =>
        (Finite.card_eq.1 (hσ q).symm).some
      let g : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv
        (f := fun x => σ (Quotient.mk s x)) (g := fun x => Quotient.mk s₀ x)
        (fun c => (Equiv.subtypeEquivRight (fun x => σ.apply_eq_iff_eq_symm_apply)).trans
          ((e (σ.symm c)).trans (Equiv.subtypeEquivRight (fun x => by simp))))
      have hg : ∀ x, Quotient.mk s₀ (g x) = σ (Quotient.mk s x) := fun x =>
        Equiv.ofFiberEquiv_map _ x
      refine ⟨MulOpposite.op g, ?_⟩
      change s₀.comap g = s
      ext x y
      rw [Setoid.comap_rel, ← Quotient.eq (r := s₀), hg, hg, σ.injective.eq_iff, Quotient.eq]
  have stab : Nat.card (MulAction.stabilizer (Equiv.Perm (Fin n))ᵐᵒᵖ s₀) =
      Nat.card {g : Equiv.Perm (Fin n) // s₀.comap g = s₀} :=
    Nat.card_congr (MulOpposite.opEquiv.symm.subtypeEquiv (fun _ => Iff.rfl))
  have ob : Nat.card (MulAction.orbit (Equiv.Perm (Fin n))ᵐᵒᵖ s₀) =
      Nat.card {s : Setoid (Fin n) // sizes s = K} :=
    by rw [orb]; rfl
  have key := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (Equiv.Perm (Fin n))ᵐᵒᵖ s₀)
  rw [Nat.card_prod, ob, stab, card_stab, h₀,
    ← Nat.card_congr (MulOpposite.opEquiv (α := Equiv.Perm (Fin n)))] at key
  rw [key, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- x.grp.order.equivalence-and-partition.07.solution -/
theorem ex07 :
    (∀ (X : Type) [Fintype X], Nat.card (Setoid X) = Nat.bell (Fintype.card X)) ∧
    Nat.bell 0 = 1 ∧
    (∀ n, Nat.bell (n + 1) = ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.bell (n - j)) ∧
    (Nat.bell 1 = 1 ∧ Nat.bell 2 = 2 ∧ Nat.bell 3 = 5 ∧ Nat.bell 4 = 15 ∧ Nat.bell 5 = 52) ∧
    ({s : Setoid (Fin 4) | sizes s = {2, 2}} =
      {Setoid.ker (![0, 0, 1, 1] : Fin 4 → Fin 2), Setoid.ker (![0, 1, 0, 1] : Fin 4 → Fin 2), Setoid.ker (![0, 1, 1, 0] : Fin 4 → Fin 2)}) ∧
    Nat.card {s : Setoid (Fin 4) // sizes s = {2, 2}} = 3 ∧
    Nat.card {s : Setoid (Fin 6) // sizes s = {2, 2, 2}} = 15 ∧
    (∀ (n : ℕ) (K : Multiset ℕ), 0 ∉ K → K.sum = n →
      Nat.card {s : Setoid (Fin n) // sizes s = K} * ((K.map Nat.factorial).prod *
        ∏ j ∈ K.toFinset, (K.count j).factorial) = n.factorial) ∧
    ({g : Equiv.Perm (Fin 4) | ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        g = Equiv.swap a b * Equiv.swap c d} =
      {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2}) ∧
    (∀ x y : Fin 4,
      (Setoid.ker (![0, 0, 1, 1] : Fin 4 → Fin 2) x y ↔ y = x ∨ y = (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) ∧
      (Setoid.ker (![0, 1, 0, 1] : Fin 4 → Fin 2) x y ↔ y = x ∨ y = (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) x) ∧
      (Setoid.ker (![0, 1, 1, 0] : Fin 4 → Fin 2) x y ↔ y = x ∨ y = (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) x)) := by
  have rec_ : ∀ n, Nat.bell (n + 1) = ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.bell (n - j) := by
    intro n
    rw [Nat.bell_succ',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * Nat.bell j)]
  have formula : ∀ (n : ℕ) (K : Multiset ℕ), 0 ∉ K → K.sum = n →
      Nat.card {s : Setoid (Fin n) // sizes s = K} =
        n.factorial / ((K.map Nat.factorial).prod *
          ∏ j ∈ K.toFinset, (K.count j).factorial) := by
    intro n K h0 hs
    have h := count_formula n K h0 hs
    have pos : 0 < (K.map Nat.factorial).prod * ∏ j ∈ K.toFinset, (K.count j).factorial := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, mul_zero] at h
      exact n.factorial_ne_zero h.symm
    rw [← h, Nat.mul_div_cancel _ pos]
  have three : Nat.card {s : Setoid (Fin 4) // sizes s = {2, 2}} = 3 := by
    rw [formula 4 {2, 2} (by decide) (by decide)]; decide
  refine ⟨fun X _ => card_setoid_bell _ X rfl, Nat.bell_zero, rec_, ?_, ?_, three, ?_, count_formula,
    ?_, ?_⟩
  · have h0 := Nat.bell_zero
    have h1 : Nat.bell 1 = 1 := by simp [rec_ 0, h0]
    have h2 : Nat.bell 2 = 2 := by simp [rec_ 1, Finset.sum_range_succ, h0, h1]
    have h3 : Nat.bell 3 = 5 := by
      simp [rec_ 2, Finset.sum_range_succ, h0, h1, h2]
    have h4 : Nat.bell 4 = 15 := by
      simp [rec_ 3, Finset.sum_range_succ, h0, h1, h2, h3, Nat.choose]
    have h5 : Nat.bell 5 = 52 := by
      simp [rec_ 4, Finset.sum_range_succ, h0, h1, h2, h3, h4, Nat.choose]
    exact ⟨h1, h2, h3, h4, h5⟩
  · have mem : ∀ f : Fin 4 → Fin 2, Surjective f →
        (∀ i, (Finset.univ.filter (fun x => f x = i)).card = 2) → sizes (Setoid.ker f) = {2, 2} := by
      intro f hf h
      rw [sizes_ker f hf]
      have : ∀ i, Nat.card {x // f x = i} = 2 := fun i => by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h i
      simp_rw [this]
      rfl
    have sub : ({Setoid.ker (![0, 0, 1, 1] : Fin 4 → Fin 2), Setoid.ker (![0, 1, 0, 1] : Fin 4 → Fin 2),
        Setoid.ker (![0, 1, 1, 0] : Fin 4 → Fin 2)} : Set (Setoid (Fin 4))) ⊆
        {s : Setoid (Fin 4) | sizes s = ({2, 2} : Multiset ℕ)} := by
      rintro s (rfl | rfl | rfl)
      · change sizes _ = _
        exact (mem (![0, 0, 1, 1] : Fin 4 → Fin 2) (by decide) (by decide) : sizes (Setoid.ker (![0, 0, 1, 1] : Fin 4 → Fin 2)) = {2, 2})
      · change sizes _ = _
        exact (mem (![0, 1, 0, 1] : Fin 4 → Fin 2) (by decide) (by decide) : sizes (Setoid.ker (![0, 1, 0, 1] : Fin 4 → Fin 2)) = {2, 2})
      · change sizes _ = _
        exact (mem (![0, 1, 1, 0] : Fin 4 → Fin 2) (by decide) (by decide) : sizes (Setoid.ker (![0, 1, 1, 0] : Fin 4 → Fin 2)) = {2, 2})
    have fin : Finite (Setoid (Fin 4)) :=
      Finite.of_injective (fun s => s.r) (fun a b h => by
        ext x y; exact iff_of_eq (congrFun (congrFun h x) y))
    have ne : ∀ (f g : Fin 4 → Fin 2) (x y : Fin 4), f x = f y → g x ≠ g y →
        Setoid.ker f ≠ Setoid.ker g := by
      intro f g x y h1 h2 e
      have : Setoid.ker f x y := h1
      rw [e] at this
      exact h2 this
    symm
    refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, Set.coe_setOf, three,
      Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact ne _ _ 0 2 (by decide) (by decide)
    · rintro (e | e)
      · exact ne _ _ 0 1 (by decide) (by decide) e
      · exact ne _ _ 0 1 (by decide) (by decide) e
  · rw [formula 6 {2, 2, 2} (by decide) (by decide)]; decide
  · ext g
    constructor
    · revert g
      change ∀ g : Equiv.Perm (Fin 4), (∃ a b c d : Fin 4, _) → g ∈ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide +kernel
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, 2, 3, by decide, rfl⟩
      · exact ⟨0, 2, 1, 3, by decide, rfl⟩
      · exact ⟨0, 3, 1, 2, by decide, rfl⟩
  · simp only [Setoid.ker_def]
    decide

/-! ## Exercise 8 -/

/-- x.grp.order.equivalence-and-partition.08.solution -/
theorem ex08 (G : Type u) [Group G] (H : Subgroup G) :
    (∀ x y : G, x * y⁻¹ ∈ H ↔ (x⁻¹)⁻¹ * y⁻¹ ∈ H) ∧
    Equivalence (fun x y : G => x * y⁻¹ ∈ H) ∧
    (∀ x : G, {y : G | x * y⁻¹ ∈ H} = (fun h => h * x) '' (H : Set G)) ∧
    ((Set.range (fun x : G => (fun h => x * h) '' (H : Set G)) =
        Set.range (fun x : G => (fun h => h * x) '' (H : Set G))) ↔
      ∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) ∧
    ((∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) ↔ H.Normal) ∧
    (∃ e : Set.range (fun x : G => (fun h => x * h) '' (H : Set G)) ≃
        Set.range (fun x : G => (fun h => h * x) '' (H : Set G)),
      ∀ x : G, (e ⟨_, x, rfl⟩ : Set G) = (fun h => h * x⁻¹) '' (H : Set G)) := by
  have memL : ∀ x y : G, y ∈ (fun h => x * h) '' (H : Set G) ↔ x⁻¹ * y ∈ H := by
    intro x y
    constructor
    · rintro ⟨h, hh, rfl⟩; simpa using hh
    · intro h; exact ⟨_, h, by simp⟩
  have memR : ∀ x y : G, y ∈ (fun h => h * x) '' (H : Set G) ↔ y * x⁻¹ ∈ H := by
    intro x y
    constructor
    · rintro ⟨h, hh, rfl⟩; simpa using hh
    · intro h; exact ⟨_, h, by simp⟩
  have swap : ∀ x y : G, x * y⁻¹ ∈ H ↔ y * x⁻¹ ∈ H := fun x y => by
    rw [← inv_mem_iff]; simp
  have normal : (∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) ↔ H.Normal := by
    constructor
    · intro h
      refine ⟨fun n hn g => ?_⟩
      have : g * n * g⁻¹ ∈ (fun h => g * h * g⁻¹) '' (H : Set G) := ⟨n, hn, rfl⟩
      rwa [h g] at this
    · intro N g
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩; exact N.conj_mem h hh g
      · intro hy
        refine ⟨g⁻¹ * y * g, ?_, by group⟩
        simpa using N.conj_mem y hy g⁻¹
  refine ⟨fun x y => by simp, ⟨fun x => by simp [one_mem], fun {x y} h => (swap x y).1 h,
    fun {x y z} h k => by simpa [mul_assoc] using mul_mem h k⟩, fun x => ?_, ?_, normal, ?_⟩
  · ext y
    rw [memR]
    exact swap x y
  · constructor
    · intro e
      have key : ∀ x : G, (fun h => x * h) '' (H : Set G) = (fun h => h * x) '' (H : Set G) := by
        intro x
        have : (fun h => x * h) '' (H : Set G) ∈
            Set.range (fun x : G => (fun h => h * x) '' (H : Set G)) := e ▸ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := this
        change (fun h => h * y) '' (H : Set G) = _ at hy
        have hx : x * y⁻¹ ∈ H := by
          rw [← memR, hy, memL]; simp [one_mem]
        rw [← hy]
        ext z
        rw [memR, memR]
        constructor
        · intro hz
          have := mul_mem hz (inv_mem hx)
          simpa [mul_assoc] using this
        · intro hz
          have := mul_mem hz hx
          simpa [mul_assoc] using this
      intro g
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩
        have : g * h ∈ (fun h => g * h) '' (H : Set G) := ⟨h, hh, rfl⟩
        rw [key, memR] at this
        exact this
      · intro hy
        have : y * g ∈ (fun h => h * g) '' (H : Set G) := ⟨y, hy, rfl⟩
        rw [← key, memL] at this
        exact ⟨_, this, by group⟩
    · intro h
      have N := normal.1 h
      have key : (fun x : G => (fun h => x * h) '' (H : Set G)) =
          (fun x : G => (fun h => h * x) '' (H : Set G)) := by
        funext x
        ext y
        rw [memL, memR]
        exact N.mem_comm_iff
      rw [key]
  · have invL : ∀ x : G, ((fun h => x * h) '' (H : Set G))⁻¹ = (fun h => h * x⁻¹) '' (H : Set G) := by
      intro x
      ext y
      rw [Set.mem_inv, memL, memR, ← inv_mem_iff]
      simp
    have invR : ∀ x : G, ((fun h => h * x) '' (H : Set G))⁻¹ = (fun h => x⁻¹ * h) '' (H : Set G) := by
      intro x
      ext y
      rw [Set.mem_inv, memR, memL, ← inv_mem_iff]
      simp
    refine ⟨⟨fun S => ⟨(S.1)⁻¹, ?_⟩, fun S => ⟨(S.1)⁻¹, ?_⟩, fun S => ?_, fun S => ?_⟩,
      fun x => invL x⟩
    · obtain ⟨_, x, rfl⟩ := S
      exact ⟨x⁻¹, (invL x).symm⟩
    · obtain ⟨_, x, rfl⟩ := S
      exact ⟨x⁻¹, (invR x).symm⟩
    · exact Subtype.ext (inv_inv _)
    · exact Subtype.ext (inv_inv _)

/-! ## Exercise 9 -/

/-- x.grp.order.equivalence-and-partition.09.solution -/
theorem ex09 (G : Type u) (K : Type v) [Group G] [Group K] (f : G →* K) :
    (∀ x y : G, f x = f y ↔ x⁻¹ * y ∈ {g : G | f g = 1}) ∧
    (∃ N : Subgroup G, (N : Set G) = {g : G | f g = 1}) ∧
    {S : Set G | S.Nonempty ∧ ∃ k, S = f ⁻¹' {k}} =
      Set.range (fun x : G => (fun h => x * h) '' {g : G | f g = 1}) ∧
    (∀ x y : G, f x = f y ↔ x * y⁻¹ ∈ {g : G | f g = 1}) ∧
    {S : Set G | S.Nonempty ∧ ∃ k, S = f ⁻¹' {k}} =
      Set.range (fun x : G => (fun h => h * x) '' {g : G | f g = 1}) ∧
    (∀ g : G, (fun h => g * h * g⁻¹) '' {g : G | f g = 1} = {g : G | f g = 1}) := by
  have a : ∀ x y : G, f x = f y ↔ f (x⁻¹ * y) = 1 := fun x y => by
    rw [map_mul, map_inv, inv_mul_eq_one]
  have c : ∀ x y : G, f x = f y ↔ f (x * y⁻¹) = 1 := fun x y => by
    rw [map_mul, map_inv, mul_inv_eq_one]
  have eqv : Equivalence (fun x y : G => f (x⁻¹ * y) = 1) := by
    have : (fun x y : G => f (x⁻¹ * y) = 1) = (fun x y => f x = f y) := by
      funext x y; exact propext (a x y).symm
    rw [this]
    exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have sub : ∃ N : Subgroup G, (N : Set G) = {g : G | f g = 1} := by
    refine ⟨{ carrier := {g | f g = 1}
              one_mem' := by simpa using eqv.refl 1
              mul_mem' := fun {p q} hp hq => ?_
              inv_mem' := fun {p} hp => ?_ }, rfl⟩
    · have h1 : f ((1 : G)⁻¹ * p) = 1 := by rw [inv_one, one_mul]; exact hp
      have h2 : f (p⁻¹ * (p * q)) = 1 := by rw [inv_mul_cancel_left]; exact hq
      have h3 := eqv.trans h1 h2
      rwa [inv_one, one_mul] at h3
    · have h1 : f ((1 : G)⁻¹ * p) = 1 := by rw [inv_one, one_mul]; exact hp
      have h2 := eqv.symm h1
      rwa [mul_one] at h2
  have fibres : ∀ (C : G → Set G), (∀ x y, y ∈ C x ↔ f y = f x) →
      {S : Set G | S.Nonempty ∧ ∃ k, S = f ⁻¹' {k}} = Set.range C := by
    intro C hC
    have hC' : ∀ x, C x = f ⁻¹' {f x} := fun x => by
      ext y; rw [hC]; rfl
    ext S
    constructor
    · rintro ⟨⟨x, hx⟩, k, rfl⟩
      have : f x = k := hx
      exact ⟨x, by rw [hC', this]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, (hC x x).2 rfl⟩, f x, hC' x⟩
  have L : ∀ x y : G, y ∈ (fun h => x * h) '' {g : G | f g = 1} ↔ f y = f x := by
    intro x y
    rw [eq_comm, a]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [inv_mul_cancel_left]; exact hh
    · intro h; exact ⟨_, h, by simp⟩
  have R : ∀ x y : G, y ∈ (fun h => h * x) '' {g : G | f g = 1} ↔ f y = f x := by
    intro x y
    rw [c]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [mul_inv_cancel_right]; exact hh
    · intro h; exact ⟨_, h, by simp⟩
  refine ⟨a, sub, fibres _ L, c, fibres _ R, fun g => ?_⟩
  ext y
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh' : f h = 1 := hh
    change f (g * h * g⁻¹) = 1
    simp [hh']
  · intro hy
    have hy' : f y = 1 := hy
    refine ⟨g⁻¹ * y * g, ?_, by group⟩
    change f (g⁻¹ * y * g) = 1
    simp [hy']

/-! ## Exercise 10 -/

/-- x.grp.order.equivalence-and-partition.10.solution -/
theorem ex10 {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (g : X → Z)
    (hf : Surjective f) (hg : Surjective g) :
    (∀ x x', f x = f x' ↔ g x = g x') ↔ ∃ h : Y → Z, Bijective h ∧ g = h ∘ f := by
  constructor
  · intro H
    choose s hs using hf
    have comm : ∀ x, g (s (f x)) = g x := fun x => (H _ _).1 (hs (f x))
    refine ⟨fun b => g (s b), ⟨fun b b' e => ?_, fun c => ?_⟩, funext fun x => (comm x).symm⟩
    · have := (H _ _).2 e
      rwa [hs, hs] at this
    · obtain ⟨x, rfl⟩ := hg c
      exact ⟨f x, comm x⟩
  · rintro ⟨h, hb, rfl⟩ x x'
    exact (hb.1.eq_iff).symm

/-! ## Exercise 11 -/

/-- x.grp.order.equivalence-and-partition.11.solution -/
theorem ex11 :
    (∀ (X : Type u) (r s : Setoid X), Equivalence (fun x y => r x y ∧ s x y) ∧
      (∀ x, {y | r x y ∧ s x y} = {y | r x y} ∩ {y | s x y}) ∧
      {C : Set X | ∃ x, C = {y | r x y ∧ s x y}} =
        {C : Set X | C.Nonempty ∧ ∃ x, C = {y | r x y} ∩ {y | s x y}}) ∧
    (∃ r s : Setoid (Fin 3),
      (∀ x y, r x y ↔ (x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∧
      (∀ x y, s x y ↔ (x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) ∧
      ((r 0 1 ∨ s 0 1) ∧ (r 1 2 ∨ s 1 2) ∧ ¬ (r 0 2 ∨ s 0 2)) ∧
      ¬ Equivalence (fun x y => r x y ∨ s x y) ∧
      (∃ y, r 0 y ∧ s y 2) ∧ (∀ y, r 2 y → y = 2) ∧ ¬ (∃ y, r 2 y ∧ s y 0) ∧
      ¬ Equivalence (fun x z => ∃ y, r x y ∧ s y z)) ∧
    (∀ (X : Type u) (r : Setoid X) (Y : Set X), Equivalence (fun a b : Y => r a.1 b.1) ∧
      (∀ y ∈ Y, {y' | y' ∈ Y ∧ r y y'} = {z | r y z} ∩ Y) ∧
      {C : Set X | ∃ y ∈ Y, C = {y' | y' ∈ Y ∧ r y y'}} =
        {C : Set X | C.Nonempty ∧ ∃ x, C = {z | r x z} ∩ Y}) ∧
    (∀ (X : Type u) (W : Type v) (r : Setoid X) (s : Setoid W),
      Equivalence (fun p q : X × W => r p.1 q.1 ∧ s p.2 q.2) ∧
      (∀ p : X × W, {q : X × W | r p.1 q.1 ∧ s p.2 q.2} = {x | r p.1 x} ×ˢ {w | s p.2 w}) ∧
      {E : Set (X × W) | ∃ p : X × W, E = {q | r p.1 q.1 ∧ s p.2 q.2}} =
        {E | ∃ C D, (∃ x, C = {x' | r x x'}) ∧ (∃ w, D = {w' | s w w'}) ∧ E = C ×ˢ D}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X r s
    refine ⟨⟨fun x => ⟨r.refl' x, s.refl' x⟩, fun h => ⟨r.symm' h.1, s.symm' h.2⟩,
      fun h k => ⟨r.trans' h.1 k.1, s.trans' h.2 k.2⟩⟩, fun x => rfl, ?_⟩
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, r.refl' x, s.refl' x⟩, x, rfl⟩
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
  · refine ⟨Setoid.ker ![0, 0, 1], Setoid.ker ![0, 1, 1], ?_⟩
    have h1 : ∀ x y, Setoid.ker ![0, 0, 1] x y ↔
        (x = y ∨ (x = (0 : Fin 3) ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
      simp only [Setoid.ker_def]; decide
    have h2 : ∀ x y, Setoid.ker ![0, 1, 1] x y ↔
        (x = y ∨ (x = (1 : Fin 3) ∧ y = 2) ∨ (x = 2 ∧ y = 1)) := by
      simp only [Setoid.ker_def]; decide
    have u3 : (Setoid.ker ![0, 0, 1] 0 1 ∨ Setoid.ker ![0, 1, 1] 0 1) ∧
        (Setoid.ker ![0, 0, 1] 1 2 ∨ Setoid.ker ![0, 1, 1] 1 2) ∧
        ¬ (Setoid.ker ![0, 0, 1] 0 2 ∨ Setoid.ker ![0, 1, 1] 0 2) := by
      simp only [h1, h2]; decide
    have c1 : ∃ y : Fin 3, Setoid.ker ![0, 0, 1] 0 y ∧ Setoid.ker ![0, 1, 1] y 2 := by
      simp only [h1, h2]; decide
    have c2 : ∀ y : Fin 3, Setoid.ker ![0, 0, 1] 2 y → y = 2 := by
      simp only [h1]; decide
    have c3 : ¬ ∃ y : Fin 3, Setoid.ker ![0, 0, 1] 2 y ∧ Setoid.ker ![0, 1, 1] y 0 := by
      simp only [h1, h2]; decide
    exact ⟨h1, h2, u3, fun e => u3.2.2 (e.trans u3.1 u3.2.1), c1, c2, c3,
      fun e => c3 (e.symm c1)⟩
  · intro X r Y
    refine ⟨⟨fun a => r.refl' _, fun h => r.symm' h, fun h k => r.trans' h k⟩,
      fun y _ => by ext z; exact and_comm, ?_⟩
    have cls : ∀ y, {y' | y' ∈ Y ∧ r y y'} = {z | r y z} ∩ Y := fun y => by
      ext z; exact and_comm
    ext C
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy, r.refl' y⟩, y, cls y⟩
    · rintro ⟨⟨y, hy0⟩, x, rfl⟩
      have hxy : r x y := hy0.1
      have hy : y ∈ Y := hy0.2
      refine ⟨y, hy, ?_⟩
      rw [cls]
      ext z
      exact and_congr_left' ⟨fun h => r.trans' (r.symm' hxy) h, fun h => r.trans' hxy h⟩
  · intro X W r s
    refine ⟨⟨fun p => ⟨r.refl' _, s.refl' _⟩, fun h => ⟨r.symm' h.1, s.symm' h.2⟩,
      fun h k => ⟨r.trans' h.1 k.1, s.trans' h.2 k.2⟩⟩, fun p => rfl, ?_⟩
    ext E
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩, rfl⟩
    · rintro ⟨C, D, ⟨x, rfl⟩, ⟨w, rfl⟩, rfl⟩
      exact ⟨(x, w), rfl⟩

end Arche.Lessons.Sol.L2.B16
