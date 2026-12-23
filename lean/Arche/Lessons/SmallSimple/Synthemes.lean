import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# Six points, fifteen synthemes and six pentads

A pair is a set with two elements, a syntheme is a set of three pairs, and a pentad is a set of
five synthemes. The set `α` of the points is any set with six elements.
-/

namespace Arche.Lessons.SmallSimple.Synthemes

set_option linter.unusedSectionVars false

open Finset Equiv

section Definitions
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A syntheme: a division of the set into three pairs. -/
def IsSyntheme (s : Finset (Finset α)) : Prop :=
  s.card = 3 ∧ (∀ e ∈ s, e.card = 2) ∧ (∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint e f) ∧
    ∀ x, ∃ e ∈ s, x ∈ e

instance : DecidablePred (IsSyntheme (α := α)) := fun s => by unfold IsSyntheme; infer_instance

/-- A pentad: a set of five synthemes in which each pair occurs exactly once. -/
def IsPentad (T : Finset (Finset (Finset α))) : Prop :=
  T.card = 5 ∧ (∀ s ∈ T, IsSyntheme s) ∧ ∀ e : Finset α, e.card = 2 → ∃! s, s ∈ T ∧ e ∈ s

end Definitions

/-! ### Renaming the points -/

section Renaming
variable {α β γ : Type*}

/-- The map of pairs given by a map of points. -/
abbrev E (e : α ≃ β) : Finset α ≃ Finset β := e.finsetCongr
/-- The map of synthemes given by a map of points. -/
abbrev R (e : α ≃ β) : Finset (Finset α) ≃ Finset (Finset β) := (E e).finsetCongr
/-- The map of pentads given by a map of points. -/
abbrev P (e : α ≃ β) : Finset (Finset (Finset α)) ≃ Finset (Finset (Finset β)) :=
  (R e).finsetCongr

lemma mem_congr {A B : Type*} (e : A ≃ B) (a : A) (s : Finset A) :
    e a ∈ e.finsetCongr s ↔ a ∈ s := by simp [Equiv.finsetCongr_apply]

lemma card_congr' {A B : Type*} (e : A ≃ B) (s : Finset A) : (e.finsetCongr s).card = s.card := by
  simp [Equiv.finsetCongr_apply]

lemma disjoint_congr {A B : Type*} (e : A ≃ B) (s t : Finset A) :
    Disjoint (e.finsetCongr s) (e.finsetCongr t) ↔ Disjoint s t := by
  simp [Equiv.finsetCongr_apply]

lemma congr_pair {A B : Type*} [DecidableEq A] [DecidableEq B] (e : A ≃ B) (a b : A) :
    e.finsetCongr {a, b} = {e a, e b} := by
  simp [Equiv.finsetCongr_apply, Finset.map_insert]

variable [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

lemma syntheme_R (e : α ≃ β) {s : Finset (Finset α)} (h : IsSyntheme s) : IsSyntheme (R e s) := by
  obtain ⟨h3, h2, hd, hc⟩ := h
  refine ⟨by rw [card_congr', h3], ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨f, rfl⟩ := (E e).surjective f
    rw [card_congr']; exact h2 f ((mem_congr _ _ _).1 hf)
  · intro f hf g hg hfg
    obtain ⟨f, rfl⟩ := (E e).surjective f
    obtain ⟨g, rfl⟩ := (E e).surjective g
    exact (disjoint_congr _ _ _).2 (hd f ((mem_congr _ _ _).1 hf) g ((mem_congr _ _ _).1 hg)
      fun h => hfg (by rw [h]))
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, hf, hx⟩ := hc x
    exact ⟨E e f, (mem_congr _ _ _).2 hf, (mem_congr _ _ _).2 hx⟩

lemma syntheme_R_iff (e : α ≃ β) {s : Finset (Finset α)} : IsSyntheme (R e s) ↔ IsSyntheme s := by
  refine ⟨fun h => ?_, syntheme_R e⟩
  have := syntheme_R e.symm h
  have e2 : R e.symm (R e s) = s := (R e).symm_apply_apply s
  rwa [e2] at this

lemma pentad_P (e : α ≃ β) {T : Finset (Finset (Finset α))} (h : IsPentad T) :
    IsPentad (P e T) := by
  obtain ⟨h5, hs, hu⟩ := h
  refine ⟨by rw [card_congr', h5], ?_, ?_⟩
  · intro s hs'
    obtain ⟨s, rfl⟩ := (R e).surjective s
    exact syntheme_R e (hs s ((mem_congr _ _ _).1 hs'))
  · intro f hf
    obtain ⟨f, rfl⟩ := (E e).surjective f
    rw [card_congr'] at hf
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hu f hf
    refine ⟨R e s, ⟨(mem_congr _ _ _).2 h1, (mem_congr _ _ _).2 h2⟩, ?_⟩
    rintro t ⟨ht, hft⟩
    obtain ⟨t, rfl⟩ := (R e).surjective t
    rw [h3 t ⟨(mem_congr _ _ _).1 ht, (mem_congr _ _ _).1 hft⟩]

end Renaming

/-! ### Step 1: two synthemes without a common pair form a hexagon -/

section Hexagon
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma syntheme_unique {s : Finset (Finset α)} (h : IsSyntheme s) {x y z : α}
    (hy : {x, y} ∈ s) (hz : {x, z} ∈ s) : y = z := by
  have he : ({x, y} : Finset α) = {x, z} := by
    by_contra hne
    exact Finset.disjoint_left.1 (h.2.2.1 _ hy _ hz hne) (by simp : x ∈ ({x, y} : Finset α))
      (by simp)
  have hxy : x ≠ y := by
    rintro rfl
    simpa using h.2.1 _ hy
  have : y ∈ ({x, z} : Finset α) := he ▸ (by simp)
  simp only [mem_insert, mem_singleton] at this
  exact this.resolve_left hxy.symm

lemma syntheme_ne {s : Finset (Finset α)} (h : IsSyntheme s) {x y : α}
    (hy : {x, y} ∈ s) : x ≠ y := by
  rintro rfl
  simpa using h.2.1 _ hy

lemma syntheme_partner {s : Finset (Finset α)} (h : IsSyntheme s) (x : α) :
    ∃ y, {x, y} ∈ s := by
  obtain ⟨e, he, hx⟩ := h.2.2.2 x
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (h.2.1 e he)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, he⟩
  · exact ⟨a, by rwa [Finset.pair_comm]⟩

-- Test statements about the members of a set on its members, not on all sets of pairs.
attribute [local instance 2000] Finset.decidableDforallFinset Finset.decidableExistsAndFinset

/-- The first set of alternate sides of the hexagon `0 1 2 3 4 5`. -/
def s₀ : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}}
/-- The other set of alternate sides. -/
def t₀ : Finset (Finset (Fin 6)) := {{1, 2}, {3, 4}, {5, 0}}

/-- The pairs of `s` and `t` form one hexagon: the points can be numbered such that `s` and `t` are
the two sets of alternate sides. -/
lemma hexagon (hα : Fintype.card α = 6) {s t : Finset (Finset α)} (hs : IsSyntheme s)
    (ht : IsSyntheme t) (hst : Disjoint s t) :
    ∃ e : Fin 6 ≃ α, R e s₀ = s ∧ R e t₀ = t := by
  have us : ∀ {x y z}, {x, y} ∈ s → {x, z} ∈ s → y = z := fun h h' => syntheme_unique hs h h'
  have ut : ∀ {x y z}, {x, y} ∈ t → {x, z} ∈ t → y = z := fun h h' => syntheme_unique ht h h'
  have ns : ∀ {x y}, {x, y} ∈ s → x ≠ y := fun h => syntheme_ne hs h
  have nt : ∀ {x y}, {x, y} ∈ t → x ≠ y := fun h => syntheme_ne ht h
  have cs : ∀ {x y}, {x, y} ∈ s → {y, x} ∈ s := fun h => by rwa [Finset.pair_comm]
  have ct : ∀ {x y}, {x, y} ∈ t → {y, x} ∈ t := fun h => by rwa [Finset.pair_comm]
  have hd : ∀ {x y}, {x, y} ∈ s → {x, y} ∈ t → False := fun h h' =>
    Finset.disjoint_left.1 hst h h'
  obtain ⟨x₁⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₂, h12⟩ := syntheme_partner hs x₁
  obtain ⟨x₃, h23⟩ := syntheme_partner ht x₂
  obtain ⟨x₄, h34⟩ := syntheme_partner hs x₃
  obtain ⟨x₅, h45⟩ := syntheme_partner ht x₄
  obtain ⟨x₆, h56⟩ := syntheme_partner hs x₅
  have n12 := ns h12
  have n23 := nt h23
  have n13 : x₁ ≠ x₃ := by rintro rfl; exact hd (cs h12) h23
  have n34 := ns h34
  have n14 : x₁ ≠ x₄ := by rintro rfl; exact n23 (us h12 (cs h34))
  have n24 : x₂ ≠ x₄ := by rintro rfl; exact n13 (us (cs h12) (cs h34))
  have n45 := nt h45
  have n35 : x₃ ≠ x₅ := by rintro rfl; exact hd (cs h34) h45
  have n25 : x₂ ≠ x₅ := by rintro rfl; exact n34 (ut h23 (ct h45))
  -- the cycle cannot close after four points: the other two points would form a common pair
  have n15 : x₁ ≠ x₅ := by
    rintro rfl
    obtain ⟨p, hp⟩ : ∃ p, p ∉ ({x₁, x₂, x₃, x₄} : Finset α) := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_four (a := x₁) (b := x₂) (c := x₃) (d := x₄)
      rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
      omega
    simp only [mem_insert, mem_singleton, not_or] at hp
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨q, hq⟩ := syntheme_partner hs p
    obtain ⟨r, hr⟩ := syntheme_partner ht p
    have q1 : q ≠ x₁ := by rintro rfl; exact p2 (us (cs hq) h12)
    have q2 : q ≠ x₂ := by rintro rfl; exact p1 (us (cs hq) (cs h12))
    have q3 : q ≠ x₃ := by rintro rfl; exact p4 (us (cs hq) h34)
    have q4 : q ≠ x₄ := by rintro rfl; exact p3 (us (cs hq) (cs h34))
    have r1 : r ≠ x₁ := by rintro rfl; exact p4 (ut (ct hr) (ct h45))
    have r2 : r ≠ x₂ := by rintro rfl; exact p3 (ut (ct hr) h23)
    have r3 : r ≠ x₃ := by rintro rfl; exact p2 (ut (ct hr) (ct h23))
    have r4 : r ≠ x₄ := by rintro rfl; exact p1 (ut (ct hr) h45)
    have qr : q ≠ r := by rintro rfl; exact hd hq hr
    have pq := ns hq
    have pr := nt hr
    have h7 : ({p, q, r, x₁, x₂, x₃, x₄} : Finset α).card = 7 := by
      repeat rw [Finset.card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]; tauto)]
      simp
    have := Finset.card_le_univ ({p, q, r, x₁, x₂, x₃, x₄} : Finset α)
    omega
  have n56 := ns h56
  have n16 : x₁ ≠ x₆ := by rintro rfl; exact n25 (us h12 (cs h56))
  have n26 : x₂ ≠ x₆ := by rintro rfl; exact n15 (us (cs h12) (cs h56))
  have n36 : x₃ ≠ x₆ := by rintro rfl; exact n45 (us h34 (cs h56))
  have n46 : x₄ ≠ x₆ := by rintro rfl; exact n35 (us (cs h34) (cs h56))
  let f : Fin 6 → α := ![x₁, x₂, x₃, x₄, x₅, x₆]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, *, Ne.symm n12, Ne.symm n13, Ne.symm n14,
      Ne.symm n15, Ne.symm n16, Ne.symm n23, Ne.symm n24, Ne.symm n25, Ne.symm n26, Ne.symm n34,
      Ne.symm n35, Ne.symm n36, Ne.symm n45, Ne.symm n46, Ne.symm n56]
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hα]⟩
  -- the cycle closes
  have h61 : {x₆, x₁} ∈ t := by
    obtain ⟨z, hz⟩ := syntheme_partner ht x₆
    obtain ⟨i, rfl⟩ := hb.2 z
    fin_cases i
    · exact hz
    · exact absurd (ut (ct hz) h23) n36.symm
    · exact absurd (ut (ct hz) (ct h23)) n26.symm
    · exact absurd (ut (ct hz) h45) n56.symm
    · exact absurd (ut (ct hz) (ct h45)) n46.symm
    · exact absurd rfl (nt hz)
  let e : Fin 6 ≃ α := Equiv.ofBijective f hb
  refine ⟨e, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_congr', hs.1]; decide)
    intro g hg
    obtain ⟨g, rfl⟩ := (E e).surjective g
    have hg := (mem_congr _ _ _).1 hg
    simp only [s₀, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> rw [congr_pair]
    exacts [h12, h34, h56]
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_congr', ht.1]; decide)
    intro g hg
    obtain ⟨g, rfl⟩ := (E e).surjective g
    have hg := (mem_congr _ _ _).1 hg
    simp only [t₀, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> rw [congr_pair]
    exacts [h23, h45, h61]

/-- The synthemes of `{0, …, 5}`: five partners of `0`, and three divisions of the other four
points for each. -/
def L : Finset (Finset (Finset (Fin 6))) :=
  {{{0, 1}, {2, 3}, {4, 5}}, {{0, 1}, {2, 4}, {3, 5}}, {{0, 1}, {2, 5}, {3, 4}},
    {{0, 2}, {1, 3}, {4, 5}}, {{0, 2}, {1, 4}, {3, 5}}, {{0, 2}, {1, 5}, {3, 4}},
    {{0, 3}, {1, 2}, {4, 5}}, {{0, 3}, {1, 4}, {2, 5}}, {{0, 3}, {1, 5}, {2, 4}},
    {{0, 4}, {1, 2}, {3, 5}}, {{0, 4}, {1, 3}, {2, 5}}, {{0, 4}, {1, 5}, {2, 3}},
    {{0, 5}, {1, 2}, {3, 4}}, {{0, 5}, {1, 3}, {2, 4}}, {{0, 5}, {1, 4}, {2, 3}}}

lemma L_syntheme : ∀ s ∈ L, IsSyntheme s := by decide +kernel

lemma L_complete : ∀ a : Fin 6, a ≠ 0 → ∃ b, b ≠ 0 ∧ b ≠ a ∧ ∀ c, c ≠ 0 → c ≠ a → c ≠ b →
    ∃ d, d ≠ 0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ e, e ≠ 0 → e ≠ a → e ≠ b → e ≠ c → e ≠ d →
      ({{0, a}, {b, c}, {d, e}} : Finset (Finset (Fin 6))) ∈ L := by decide +kernel

lemma mem_L {s : Finset (Finset (Fin 6))} : s ∈ L ↔ IsSyntheme s := by
  refine ⟨L_syntheme s, fun h => ?_⟩
  have us : ∀ {x y z}, {x, y} ∈ s → {x, z} ∈ s → y = z := fun h1 h2 => syntheme_unique h h1 h2
  have cs : ∀ {x y}, {x, y} ∈ s → {y, x} ∈ s := fun h => by rwa [Finset.pair_comm]
  obtain ⟨a, ha⟩ := syntheme_partner h 0
  obtain ⟨b, b0, ba, hb⟩ := L_complete a (syntheme_ne h ha).symm
  obtain ⟨c, hc⟩ := syntheme_partner h b
  obtain ⟨d, d0, da, db, dc, hd⟩ := hb c (by rintro rfl; exact ba (us (cs hc) ha))
    (by rintro rfl; exact b0 (us (cs hc) (cs ha))) (syntheme_ne h hc).symm
  obtain ⟨e, he⟩ := syntheme_partner h d
  have hL := hd e (by rintro rfl; exact da (us (cs he) ha))
    (by rintro rfl; exact d0 (us (cs he) (cs ha))) (by rintro rfl; exact dc (us (cs he) hc))
    (by rintro rfl; exact db (us (cs he) (cs hc))) (syntheme_ne h he).symm
  convert hL using 1
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [h.1, (L_syntheme _ hL).1])
  intro g hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> assumption

/-- The three synthemes that contain one long diagonal of the hexagon each. -/
def oneLong : Finset (Finset (Finset (Fin 6))) :=
  {{{0, 3}, {2, 4}, {1, 5}}, {{1, 4}, {3, 5}, {2, 0}}, {{2, 5}, {4, 0}, {3, 1}}}

/-- The three long diagonals together. -/
def long : Finset (Finset (Fin 6)) := {{0, 3}, {1, 4}, {2, 5}}

/-- A syntheme formed of the other nine pairs contains three long diagonals or one. -/
lemma of_nine_pairs : ∀ r ∈ L, ¬ Disjoint s₀ r ∨ ¬ Disjoint t₀ r ∨ r = long ∨ r ∈ oneLong := by
  decide +kernel

/-- The three long diagonals leave two triangles, which contain no syntheme. -/
lemma long_meets : ∀ r ∈ oneLong, ¬ Disjoint long r := by decide +kernel

/-- The hexagon and the three synthemes with a long diagonal. -/
def T₀ : Finset (Finset (Finset (Fin 6))) := insert s₀ (insert t₀ oneLong)

lemma T₀_pentad : IsPentad T₀ := by
  refine ⟨by decide +kernel, by decide +kernel, fun e he => ?_⟩
  have h : ∀ a b : Fin 6, a ≠ b →
      ∃ s ∈ T₀, {a, b} ∈ s ∧ ∀ s' ∈ T₀, {a, b} ∈ s' → s' = s := by decide +kernel
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  obtain ⟨s, h1, h2, h3⟩ := h a b hab
  exact ⟨s, ⟨h1, h2⟩, fun s' h' => h3 s' h'.1 h'.2⟩

/-- Two different synthemes of a pentad have no common pair. -/
lemma pentad_disjoint {T : Finset (Finset (Finset α))} (hT : IsPentad T) {s t : Finset (Finset α)}
    (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) : Disjoint s t :=
  Finset.disjoint_left.2 fun e he he' =>
    hst ((hT.2.2 e ((hT.2.1 s hs).2.1 e he)).unique ⟨hs, he⟩ ⟨ht, he'⟩)

lemma T₀_unique {T : Finset (Finset (Finset (Fin 6)))} (hT : IsPentad T) (hs : s₀ ∈ T)
    (ht : t₀ ∈ T) : T = T₀ := by
  have h : ∀ r ∈ T, r = s₀ ∨ r = t₀ ∨ r = long ∨ r ∈ oneLong := by
    intro r hr
    by_cases h1 : r = s₀
    · exact Or.inl h1
    by_cases h2 : r = t₀
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (((of_nine_pairs r (mem_L.2 (hT.2.1 r hr))).resolve_left
      (not_not.2 (pentad_disjoint hT hs hr (Ne.symm h1)))).resolve_left
      (not_not.2 (pentad_disjoint hT ht hr (Ne.symm h2)))))
  have hlong : long ∉ T := by
    intro hl
    have hsub : T ⊆ {s₀, t₀, long} := by
      intro r hr
      simp only [mem_insert, mem_singleton]
      rcases h r hr with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · by_contra hne
        push Not at hne
        exact long_meets r h (pentad_disjoint hT hl hr hne.2.2.symm)
    have h5 := (Finset.card_le_card hsub).trans Finset.card_le_three
    rw [hT.1] at h5
    omega
  refine Finset.eq_of_subset_of_card_le (fun r hr => ?_)
    (by rw [hT.1, T₀_pentad.1])
  rcases h r hr with h | h | h | h
  · simp [T₀, h]
  · simp [T₀, h]
  · exact absurd (h ▸ hr) hlong
  · exact mem_insert_of_mem (mem_insert_of_mem h)

/-- Step 1: two synthemes without a common pair lie in exactly one pentad. -/
theorem unique_pentad (hα : Fintype.card α = 6) {s t : Finset (Finset α)} (hs : IsSyntheme s)
    (ht : IsSyntheme t) (hst : Disjoint s t) : ∃! T, IsPentad T ∧ s ∈ T ∧ t ∈ T := by
  obtain ⟨e, rfl, rfl⟩ := hexagon hα hs ht hst
  refine ⟨P e T₀, ⟨pentad_P e T₀_pentad, (mem_congr _ _ _).2 (by simp [T₀]),
    (mem_congr _ _ _).2 (by simp [T₀])⟩, ?_⟩
  rintro T ⟨hT, h1, h2⟩
  obtain ⟨T, rfl⟩ := (P e).surjective T
  have hT' : IsPentad T := by
    have := pentad_P e.symm hT
    have e2 : P e.symm (P e T) = T := (P e).symm_apply_apply T
    rwa [e2] at this
  rw [T₀_unique hT' ((mem_congr _ _ _).1 h1) ((mem_congr _ _ _).1 h2)]

end Hexagon

/-! ### Step 2: counting -/

section Counting
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A numbering of the points. -/
noncomputable def numbering (hα : Fintype.card α = 6) : Fin 6 ≃ α :=
  (Fintype.equivFinOfCardEq hα).symm

open Classical in
/-- The set of all synthemes. -/
noncomputable def S (α : Type*) [DecidableEq α] [Fintype α] : Finset (Finset (Finset α)) :=
  univ.filter IsSyntheme

open Classical in
/-- The set of all pentads. -/
noncomputable def Y (α : Type*) [DecidableEq α] [Fintype α] :
    Finset (Finset (Finset (Finset α))) := univ.filter IsPentad

lemma mem_S {s : Finset (Finset α)} : s ∈ S α ↔ IsSyntheme s := by simp [S]
lemma mem_Y {T : Finset (Finset (Finset α))} : T ∈ Y α ↔ IsPentad T := by simp [Y]

lemma S_eq (e : Fin 6 ≃ α) : S α = L.map (R e).toEmbedding := by
  ext s
  obtain ⟨s, rfl⟩ := (R e).surjective s
  rw [mem_S, syntheme_R_iff, ← mem_L]
  exact (Finset.mem_map' _).symm

lemma L_card : L.card = 15 := by decide +kernel
attribute [local instance 2000] Finset.decidableDforallFinset Finset.decidableExistsAndFinset in
lemma L_apart : ∀ s ∈ L, (L.filter (Disjoint s)).card = 8 := by decide +kernel

/-- There are fifteen synthemes. -/
theorem card_S (hα : Fintype.card α = 6) : (S α).card = 15 := by
  rw [S_eq (numbering hα), card_map, L_card]

/-- Each syntheme has no common pair with eight others. -/
lemma card_apart (hα : Fintype.card α = 6) {s : Finset (Finset α)} (hs : s ∈ S α) :
    ((S α).filter (Disjoint s)).card = 8 := by
  obtain ⟨s, rfl⟩ := (R (numbering hα)).surjective s
  rw [mem_S, syntheme_R_iff, ← mem_L] at hs
  rw [S_eq (numbering hα), Finset.filter_map, card_map, ← L_apart s hs]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  exact disjoint_congr _ _ _

/-- For two synthemes without a common pair, exactly one pentad contains both. -/
lemma card_pentads_pair (hα : Fintype.card α = 6) {s t : Finset (Finset α)} (hs : s ∈ S α)
    (ht : t ∈ S α) (hst : Disjoint s t) : ((Y α).filter fun T => s ∈ T ∧ t ∈ T).card = 1 := by
  obtain ⟨T, hT, hu⟩ := unique_pentad hα (mem_S.1 hs) (mem_S.1 ht) hst
  refine Finset.card_eq_one.2 ⟨T, ?_⟩
  ext T'
  rw [mem_filter, mem_Y, mem_singleton]
  exact ⟨fun h => hu T' h, fun h => h ▸ hT⟩

lemma syntheme_nonempty {s : Finset (Finset α)} (hs : IsSyntheme s) : s.Nonempty :=
  Finset.card_pos.1 (by rw [hs.1]; norm_num)

lemma not_disjoint_self {s : Finset (Finset α)} (hs : IsSyntheme s) : ¬ Disjoint s s := by
  rw [disjoint_self, Finset.bot_eq_empty]
  exact (syntheme_nonempty hs).ne_empty

/-- There are six pentads: the `15 · 8` ordered pairs of synthemes without a common pair are
distributed to the pentads, `5 · 4` to each. -/
theorem card_Y (hα : Fintype.card α = 6) : (Y α).card = 6 := by
  let D := (S α ×ˢ S α).filter fun p => Disjoint p.1 p.2
  have hD : D.card = 15 * 8 := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl fun s hs => card_apart hα hs, Finset.sum_const, card_S hα, smul_eq_mul]
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Y α) (t := D)
    (fun T p => p.1 ∈ T ∧ p.2 ∈ T)
  have h1 : ∀ T ∈ Y α, (D.bipartiteAbove (fun T p => p.1 ∈ T ∧ p.2 ∈ T) T).card = 20 := by
    intro T hT
    have hT := mem_Y.1 hT
    have : D.bipartiteAbove (fun T p => p.1 ∈ T ∧ p.2 ∈ T) T = T.offDiag := by
      ext ⟨s, t⟩
      simp only [Finset.bipartiteAbove, D, mem_filter, mem_product, mem_offDiag, mem_S]
      constructor
      · rintro ⟨⟨⟨hs, -⟩, hd⟩, h1, h2⟩
        exact ⟨h1, h2, fun h => not_disjoint_self hs (h ▸ hd)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨hT.2.1 s h1, hT.2.1 t h2⟩, pentad_disjoint hT h1 h2 h3⟩, h1, h2⟩
    rw [this, Finset.offDiag_card, hT.1]
  have h2 : ∀ p ∈ D, ((Y α).bipartiteBelow (fun T p => p.1 ∈ T ∧ p.2 ∈ T) p).card = 1 := by
    intro p hp
    simp only [D, mem_filter, mem_product] at hp
    exact card_pentads_pair hα hp.1.1 hp.1.2 hp.2
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    hD, smul_eq_mul, smul_eq_mul] at h
  omega

/-- Every syntheme lies in exactly two pentads: each of them contains four of the eight synthemes
without a common pair with it. -/
theorem card_pentads_syntheme (hα : Fintype.card α = 6) {s : Finset (Finset α)} (hs : s ∈ S α) :
    ((Y α).filter fun T => s ∈ T).card = 2 := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Y α).filter fun T => s ∈ T) (t := (S α).filter (Disjoint s)) (fun T t => t ∈ T)
  have h1 : ∀ T ∈ (Y α).filter fun T => s ∈ T,
      (((S α).filter (Disjoint s)).bipartiteAbove (fun T t => t ∈ T) T).card = 4 := by
    intro T hT
    obtain ⟨hT, hsT⟩ := mem_filter.1 hT
    have hT := mem_Y.1 hT
    have : ((S α).filter (Disjoint s)).bipartiteAbove (fun T t => t ∈ T) T = T.erase s := by
      ext t
      simp only [Finset.bipartiteAbove, mem_filter, mem_erase, mem_S]
      constructor
      · rintro ⟨⟨ht, hd⟩, h⟩
        exact ⟨fun h' => not_disjoint_self ht (h' ▸ hd), h⟩
      · rintro ⟨hne, h⟩
        exact ⟨⟨hT.2.1 t h, pentad_disjoint hT hsT h hne.symm⟩, h⟩
    rw [this, card_erase_of_mem hsT, hT.1]
  have h2 : ∀ t ∈ (S α).filter (Disjoint s),
      (((Y α).filter fun T => s ∈ T).bipartiteBelow (fun T t => t ∈ T) t).card = 1 := by
    intro t ht
    obtain ⟨ht, hd⟩ := mem_filter.1 ht
    rw [Finset.bipartiteBelow, Finset.filter_filter]
    exact card_pentads_pair hα hs ht hd
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    card_apart hα hs, smul_eq_mul, smul_eq_mul] at h
  omega

/-- Two different pentads have at most one common syntheme, by the first step. -/
lemma card_inter_le (hα : Fintype.card α = 6) {T T' : Finset (Finset (Finset α))}
    (hT : IsPentad T) (hT' : IsPentad T') (hne : T ≠ T') : (T ∩ T').card ≤ 1 := by
  refine Finset.card_le_one.2 fun s hs t ht => ?_
  by_contra hst
  rw [mem_inter] at hs ht
  exact hne ((unique_pentad hα (hT.2.1 s hs.1) (hT.2.1 t ht.1)
    (pentad_disjoint hT hs.1 ht.1 hst)).unique ⟨hT, hs.1, ht.1⟩ ⟨hT', hs.2, ht.2⟩)

/-- Any two pentads have exactly one syntheme in common: there are as many pairs of pentads as
synthemes. -/
theorem card_inter (hα : Fintype.card α = 6) {T T' : Finset (Finset (Finset α))}
    (hT : IsPentad T) (hT' : IsPentad T') (hne : T ≠ T') : (T ∩ T').card = 1 := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Y α).offDiag) (t := S α) (fun p s => s ∈ p.1 ∧ s ∈ p.2)
  have h1 : ∀ p ∈ (Y α).offDiag,
      (S α).bipartiteAbove (fun p s => s ∈ p.1 ∧ s ∈ p.2) p = p.1 ∩ p.2 := by
    intro p hp
    ext s
    simp only [Finset.bipartiteAbove, mem_filter, mem_inter, mem_S, and_iff_right_iff_imp]
    exact fun h => (mem_Y.1 (mem_offDiag.1 hp).1).2.1 s h.1
  have h2 : ∀ s ∈ S α,
      ((Y α).offDiag.bipartiteBelow (fun p s => s ∈ p.1 ∧ s ∈ p.2) s).card = 2 := by
    intro s hs
    have : (Y α).offDiag.bipartiteBelow (fun p s => s ∈ p.1 ∧ s ∈ p.2) s =
        ((Y α).filter fun T => s ∈ T).offDiag := by
      ext ⟨T, T'⟩
      simp only [Finset.bipartiteBelow, mem_filter, mem_offDiag]
      tauto
    rw [this, Finset.offDiag_card, card_pentads_syntheme hα hs]
  have hsum : ∑ p ∈ (Y α).offDiag, (p.1 ∩ p.2).card = ∑ _p ∈ (Y α).offDiag, 1 := by
    rw [← Finset.sum_congr rfl fun p hp => congrArg Finset.card (h1 p hp), h,
      Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, card_S hα,
      Finset.offDiag_card, card_Y hα]
    norm_num
  have hle : ∀ p ∈ (Y α).offDiag, (p.1 ∩ p.2).card ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    exact card_inter_le hα (mem_Y.1 h1) (mem_Y.1 h2) h3
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum (T, T')
    (mem_offDiag.2 ⟨mem_Y.2 hT, mem_Y.2 hT', hne⟩)

end Counting

/-! ### Steps 3 and 4: the action on the pentads -/

section Action
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The set of the pentads, as a type. -/
abbrev Pentads (α : Type*) [DecidableEq α] [Fintype α] :=
  {T : Finset (Finset (Finset α)) // IsPentad T}

lemma R_mul (σ τ : Perm α) (s : Finset (Finset α)) : R (σ * τ) s = R σ (R τ s) := by
  change (Equiv.finsetCongr (Equiv.finsetCongr (τ.trans σ))) s = _
  rw [← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_trans]; rfl

lemma P_mul (σ τ : Perm α) (T : Finset (Finset (Finset α))) : P (σ * τ) T = P σ (P τ T) := by
  change (Equiv.finsetCongr (Equiv.finsetCongr (Equiv.finsetCongr (τ.trans σ)))) T = _
  rw [← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_trans]; rfl

lemma P_one (T : Finset (Finset (Finset α))) : P (1 : Perm α) T = T := by
  change (Equiv.finsetCongr (Equiv.finsetCongr (Equiv.finsetCongr (Equiv.refl α)))) T = _
  simp

/-- The permutations of the points act on the pentads: `σ` maps a pentad to the set of the images
of its synthemes. -/
def act (α : Type*) [DecidableEq α] [Fintype α] : Perm α →* Perm (Pentads α) :=
  MonoidHom.toHomPerm
    { toFun := fun σ T => ⟨P σ T.1, pentad_P σ T.2⟩
      map_one' := funext fun T => Subtype.ext (P_one T.1)
      map_mul' := fun σ τ => funext fun T => Subtype.ext (P_mul σ τ T.1) }

lemma act_apply (σ : Perm α) (T : Pentads α) : (act α σ T).1 = P σ T.1 := rfl

lemma card_pentads (hα : Fintype.card α = 6) : Nat.card (Pentads α) = 6 := by
  rw [← card_Y hα]
  exact Nat.subtype_card _ fun _ => mem_Y

/-- Step 3: a transposition fixes no pentad. -/
theorem swap_fixes_none (hα : Fintype.card α = 6) {x y : α} (hxy : x ≠ y) (T : Pentads α) :
    act α (swap x y) T ≠ T := by
  intro hfix
  have hfix : P (swap x y) T.1 = T.1 := congrArg Subtype.val hfix
  have hT := T.2
  -- a third point `z`, and the syntheme of `T` with the pair `x z`
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset α) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_two (a := x) (b := y)
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨s, ⟨hs, hxz⟩, -⟩ := hT.2.2 {x, z} (Finset.card_pair (Ne.symm hz.1))
  have hsyn := hT.2.1 s hs
  have us : ∀ {x y z}, {x, y} ∈ s → {x, z} ∈ s → y = z := fun h h' => syntheme_unique hsyn h h'
  have cs : ∀ {x y}, {x, y} ∈ s → {y, x} ∈ s := fun h => by rwa [Finset.pair_comm]
  obtain ⟨a, hya⟩ := syntheme_partner hsyn y
  -- the third pair `b c`
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({x, y, z, a} : Finset α) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_four (a := x) (b := y) (c := z) (d := a)
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hb
  obtain ⟨bx, bY, bz, ba⟩ := hb
  obtain ⟨c, hbc⟩ := syntheme_partner hsyn b
  have cx : c ≠ x := by rintro rfl; exact bz (us (cs hbc) hxz)
  have cy : c ≠ y := by rintro rfl; exact ba (us (cs hbc) hya)
  -- `τ s` is in `T` and contains `b c`, so it is `s`; but it contains `y z`
  have hs' : R (swap x y) s ∈ T.1 := by rw [← hfix]; exact (mem_congr _ _ _).2 hs
  have h1 : {b, c} ∈ R (swap x y) s := by
    have := (mem_congr (E (swap x y)) _ _).2 hbc
    rwa [congr_pair, swap_apply_of_ne_of_ne bx bY, swap_apply_of_ne_of_ne cx cy] at this
  have h2 : {y, z} ∈ R (swap x y) s := by
    have := (mem_congr (E (swap x y)) _ _).2 hxz
    rwa [congr_pair, swap_apply_left, swap_apply_of_ne_of_ne hz.1 hz.2] at this
  have h3 : R (swap x y) s = s :=
    (hT.2.2 {b, c} (hsyn.2.1 _ hbc)).unique ⟨hs', h1⟩ ⟨hs, hbc⟩
  rw [h3] at h2
  exact hxy (us (cs hxz) (cs h2))

/-- Step 3: a transposition acts on the pentads as a product of three disjoint transpositions. -/
theorem swap_cycleType (hα : Fintype.card α = 6) {x y : α} (hxy : x ≠ y)
    [Fintype (Pentads α)] [DecidableEq (Pentads α)] :
    (act α (swap x y)).cycleType = {2, 2, 2} := by
  have h2 : act α (swap x y) ^ 2 = 1 := by
    rw [← map_pow, pow_two, swap_mul_self, map_one]
  have hne : act α (swap x y) ≠ 1 := by
    intro h
    have : Nonempty (Pentads α) := (Nat.card_pos_iff.1 (by rw [card_pentads hα]; norm_num)).1
    exact swap_fixes_none hα hxy (Classical.arbitrary _) (by rw [h]; rfl)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (σ := act α (swap x y))
    (by rw [orderOf_eq_prime h2 hne]; exact Nat.prime_two)
  rw [orderOf_eq_prime h2 hne] at hn
  have hs := Perm.sum_cycleType (act α (swap x y))
  have hu : (act α (swap x y)).supportFinset = univ := by
    ext T
    simpa using swap_fixes_none hα hxy T
  rw [hu, hn, Finset.card_univ, ← Nat.card_eq_fintype_card, card_pentads hα] at hs
  have : n = 2 := by simp at hs; omega
  rw [hn, this]
  rfl

lemma two_with_pair : ∀ i j : Fin 6, i ≠ j → ∃ s ∈ L, ∃ s' ∈ L, s ∩ s' = {{i, j}} := by
  decide +kernel

/-- Step 4: only the identity fixes all pentads. -/
theorem act_injective (hα : Fintype.card α = 6) : Function.Injective (act α) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h1 : ∀ T, IsPentad T → P σ T = T := fun T hT => by
    have := congrArg (fun g : Perm (Pentads α) => (g ⟨T, hT⟩).1) hσ
    exact this
  -- it fixes all synthemes, as each one is the only common element of two pentads
  have h2 : ∀ s, IsSyntheme s → R σ s = s := by
    intro s hs
    obtain ⟨T, T', hne, hTT⟩ := Finset.card_eq_two.1 (card_pentads_syntheme hα (mem_S.2 hs))
    have hT := mem_filter.1 (hTT ▸ mem_insert_self T {T'} : T ∈ (Y α).filter fun T => s ∈ T)
    have hT' := mem_filter.1 (hTT ▸ mem_insert_of_mem (mem_singleton_self T') :
      T' ∈ (Y α).filter fun T => s ∈ T)
    have hc := card_inter hα (mem_Y.1 hT.1) (mem_Y.1 hT'.1) hne
    refine Finset.card_le_one.1 hc.le _ (mem_inter.2 ⟨?_, ?_⟩) _ (mem_inter.2 ⟨hT.2, hT'.2⟩)
    · rw [← h1 T (mem_Y.1 hT.1)]; exact (mem_congr _ _ _).2 hT.2
    · rw [← h1 T' (mem_Y.1 hT'.1)]; exact (mem_congr _ _ _).2 hT'.2
  -- it fixes all pairs, as each one is the only common pair of two synthemes
  have h3 : ∀ x y : α, x ≠ y → E σ {x, y} = {x, y} := by
    intro x y hxy
    let e := numbering hα
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    obtain ⟨s, hs, s', hs', hss⟩ := two_with_pair i j (fun h => hxy (by rw [h]))
    have hij : {i, j} ∈ s ∩ s' := hss ▸ mem_singleton_self _
    rw [mem_inter] at hij
    have m : ∀ t ∈ L, {i, j} ∈ t → E σ {e i, e j} ∈ R e t := by
      intro t ht h
      rw [← h2 _ (syntheme_R e (mem_L.1 ht))]
      refine (mem_congr _ _ _).2 ?_
      rw [← congr_pair]
      exact (mem_congr _ _ _).2 h
    have k := m s hs hij.1
    have k' := m s' hs' hij.2
    obtain ⟨f, hf⟩ := (E e).surjective (E σ {e i, e j})
    rw [← hf] at k k' ⊢
    have : f ∈ s ∩ s' := mem_inter.2 ⟨(mem_congr _ _ _).1 k, (mem_congr _ _ _).1 k'⟩
    rw [hss, mem_singleton] at this
    rw [this, congr_pair]
  -- it fixes all points
  ext x
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ({x} : Finset α) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_singleton x
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
    omega
  rw [mem_singleton] at hy
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset α) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_two (a := x) (b := y)
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hz
  have a1 : σ x ∈ ({x, y} : Finset α) := by
    rw [← h3 x y (Ne.symm hy), congr_pair]; simp
  have a2 : σ x ∈ ({x, z} : Finset α) := by
    rw [← h3 x z (Ne.symm hz.1), congr_pair]; simp
  simp only [mem_insert, mem_singleton] at a1 a2
  rcases a1 with h | h
  · exact h
  · rcases a2 with h' | h'
    · exact h'
    · exact absurd (h'.symm.trans h) hz.2

/-- Step 4: the action is an isomorphism, as both groups have `720` elements. -/
theorem act_bijective (hα : Fintype.card α = 6) : Function.Bijective (act α) := by
  classical
  have : Fintype (Pentads α) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨act_injective hα, ?_⟩
  rw [Fintype.card_perm, Fintype.card_perm, hα, ← Nat.card_eq_fintype_card, card_pentads hα]

end Action

/-- The automorphism of `S₆` given by a numbering of the pentads. -/
noncomputable def sixAut (e : Pentads (Fin 6) ≃ Fin 6) : MulAut (Perm (Fin 6)) :=
  (MulEquiv.ofBijective (act (Fin 6)) (act_bijective (by simp))).trans e.permCongrHom

/-- Step 4: this automorphism is not inner: an inner one maps the transposition of `0` and `1` to a
transposition, which fixes a point, and this one maps it to a permutation without fixed points. -/
theorem sixAut_not_inner (e : Pentads (Fin 6) ≃ Fin 6) (g : Perm (Fin 6)) :
    sixAut e ≠ MulAut.conj g := by
  intro h
  refine swap_fixes_none (α := Fin 6) (by simp) (show (0 : Fin 6) ≠ 1 by decide) (e.symm (g 2)) ?_
  have h1 : sixAut e (swap 0 1) (g 2) = g 2 := by
    rw [h, MulAut.conj_apply]
    simp only [Perm.mul_apply, Perm.inv_def, symm_apply_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact e.injective (h1.trans (e.apply_symm_apply _).symm)

/-- `grp.small-simple.synthemes.proof`: Sylvester's synthemes and pentads for a set of six points.
(a) There are fifteen synthemes and six pentads; two synthemes without a common pair lie in exactly
one pentad; every syntheme lies in exactly two pentads; any two pentads have exactly one syntheme
in common. (b) The action on the pentads is an isomorphism of the symmetric groups, and it maps each
transposition to a product of three disjoint transpositions. (c) For the points `0, …, 5` and any
numbering of the pentads, the automorphism of `S₆` that one obtains is not inner. -/
theorem synthemes {α : Type*} [DecidableEq α] [Fintype α] (hα : Fintype.card α = 6) :
    (Nat.card {s : Finset (Finset α) // IsSyntheme s} = 15 ∧ Nat.card (Pentads α) = 6 ∧
      (∀ s t : Finset (Finset α), IsSyntheme s → IsSyntheme t → Disjoint s t →
        ∃! T, IsPentad T ∧ s ∈ T ∧ t ∈ T) ∧
      (∀ s : Finset (Finset α), IsSyntheme s → Nat.card {T : Pentads α // s ∈ T.1} = 2) ∧
      (∀ T T' : Pentads α, T ≠ T' → ∃! s, s ∈ T.1 ∧ s ∈ T'.1)) ∧
    (Function.Bijective (act α) ∧
      ∀ [Fintype (Pentads α)] [DecidableEq (Pentads α)] (x y : α), x ≠ y →
        (act α (swap x y)).cycleType = {2, 2, 2}) ∧
    ∀ (e : Pentads (Fin 6) ≃ Fin 6) (g : Perm (Fin 6)), sixAut e ≠ MulAut.conj g := by
  classical
  refine ⟨⟨?_, card_pentads hα, fun s t hs ht => unique_pentad hα hs ht, fun s hs => ?_,
    fun T T' hne => ?_⟩, ⟨act_bijective hα, fun x y h => swap_cycleType hα h⟩, sixAut_not_inner⟩
  · rw [← card_S hα]
    exact Nat.subtype_card _ fun _ => mem_S
  · rw [← card_pentads_syntheme hα (mem_S.2 hs),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter IsPentad fun T => s ∈ T)]
    exact Nat.subtype_card _ fun T => by rw [mem_filter, mem_Y]
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1
      (card_inter hα T.2 T'.2 fun h => hne (Subtype.ext h))
    refine ⟨s, mem_inter.1 (hs ▸ mem_singleton_self s), fun t ht => ?_⟩
    exact mem_singleton.1 (hs ▸ mem_inter.2 ht)

end Arche.Lessons.SmallSimple.Synthemes
