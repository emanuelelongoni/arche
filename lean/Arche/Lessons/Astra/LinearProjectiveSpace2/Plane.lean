import Arche.Lessons.Astra.LinearProjectiveSpace1.Space

namespace Arche.Lessons.Astra.LinearProjectiveSpace2.Plane

abbrev K := ZMod 2
abbrev V := Fin 3 → K
abbrev P := {x : V // x ≠ 0}

def Line (s : Set P) : Prop :=
  ∃ a b c : P, a ≠ b ∧ c.val = a.val + b.val ∧ s = {a,b,c}

open Arche.Lessons.Astra.LinearProjectiveSpace1 Module

theorem points : Nat.card P = 7 := by
  rw [P, Space.card_ne, V, Nat.card_fun, Nat.card_fin, K, Nat.card_zmod]
  norm_num

/-- With only one nonzero scalar the projective quotient has singleton fibres. -/
noncomputable def point : P ≃ Duality.Point 3 K :=
  Equiv.ofBijective (fun p => Projectivization.mk K p.val p.property) (by
    constructor
    · intro p q e
      obtain ⟨k,hk⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp e
      have one : ∀ a : Kˣ, a = 1 := by decide
      rw [one k, one_smul] at hk
      exact Subtype.ext hk.symm
    · intro p
      induction p using Projectivization.ind with
      | h v hv => exact ⟨⟨v,hv⟩,rfl⟩)

theorem mem (x : P) (U : Submodule K V) : x.val ∈ U ↔ (point x).submodule ≤ U := by
  change _ ↔ (Projectivization.mk K x.val x.property).submodule ≤ U
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

theorem singleton (U : Submodule K V) (d : finrank K U = 1) :
    ∃! a : P, ∀ x : V, x ∈ U ↔ x = 0 ∨ x = a.val := by
  obtain ⟨a,ha⟩ := point.surjective (Projectivization.mk'' U d)
  have he : (point a).submodule = U := by rw [ha, Projectivization.submodule_mk'']
  refine ⟨a, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      by_cases hz : x = 0
      · exact .inl hz
      let p : P := ⟨x,hz⟩
      have e : (point p).submodule = U := Submodule.eq_of_le_of_finrank_eq
        ((mem p U).mp hx) ((point p).finrank_submodule.trans d.symm)
      exact .inr (congrArg Subtype.val
        (point.injective (Projectivization.submodule_injective (e.trans he.symm))))
    · rintro (rfl | rfl)
      · exact U.zero_mem
      · exact (mem a U).mpr he.le
  · intro b h
    exact Subtype.ext (((h _).mp ((mem a U).mpr he.le)).resolve_left a.property).symm

def onLine (L : Space.Line 3 K) : Set P := {p | p.val ∈ L.val}

theorem size (L : Space.Line 3 K) : (onLine L).ncard = 3 := by
  let e : onLine L ≃ Space.On L.val := point.subtypeEquiv fun x => mem x L.val
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Space.count_l, K, Nat.card_zmod]

theorem add_self (x : V) : x + x = 0 := by
  funext i
  exact (show ∀ y : K, y + y = 0 by decide) (x i)

theorem sum_ne {a b : P} (hab : a ≠ b) : a.val + b.val ≠ 0 := by
  intro e
  exact hab (Subtype.ext (add_right_cancel (e.trans (add_self b.val).symm)))

theorem triple {a b c : P} (hab : a ≠ b) (hc : c.val = a.val + b.val)
    (L : Space.Line 3 K) (ha : a ∈ onLine L) (hb : b ∈ onLine L) :
    onLine L = {a,b,c} := by
  have ac : a ≠ c := by
    intro e
    rw [← e] at hc
    exact b.property (add_left_cancel (hc.symm.trans (add_zero _).symm))
  have bc : b ≠ c := by
    intro e
    rw [← e] at hc
    exact a.property (add_right_cancel (hc.symm.trans (zero_add _).symm))
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · have hh : c ∈ onLine L := show c.val ∈ L.val by rw [hc]; exact L.val.add_mem ha hb
    simp [Set.insert_subset_iff, ha, hb, hh]
  · rw [size, Set.ncard_insert_of_notMem (by simp [hab, ac]), Set.ncard_pair bc]

theorem isLine (L : Space.Line 3 K) : Line (onLine L) := by
  obtain ⟨a,ha,b,hb,hab⟩ := (Set.one_lt_ncard (Set.toFinite (onLine L))).mp
    (by rw [size]; norm_num)
  exact ⟨a,b,⟨_,sum_ne hab⟩,hab,rfl,triple hab rfl L ha hb⟩

theorem exists_line (s : Set P) (hs : Line s) : ∃ L : Space.Line 3 K, onLine L = s := by
  obtain ⟨a,b,c,hab,hc,rfl⟩ := hs
  let L : Space.Line 3 K := ⟨_, (Space.line _ _ (point.injective.ne hab)).1⟩
  exact ⟨L, triple hab hc L ((mem a L.val).mpr le_sup_left) ((mem b L.val).mpr le_sup_right)⟩

theorem third {a b c : P} (hab : a ≠ b) (h : Line {a,b,c}) : c.val = a.val + b.val := by
  obtain ⟨L,hL⟩ := exists_line _ h
  have ha : a ∈ onLine L := by rw [hL]; simp
  have hb : b ∈ onLine L := by rw [hL]; simp
  let p : P := ⟨_, sum_ne hab⟩
  have hp : p ∈ onLine L := L.val.add_mem ha hb
  rw [hL, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with e | e | e
  · have eq : a.val + b.val = a.val := congrArg Subtype.val e
    exact (b.property (add_left_cancel (eq.trans (add_zero _).symm))).elim
  · have eq : a.val + b.val = b.val := congrArg Subtype.val e
    exact (a.property (add_right_cancel (eq.trans (zero_add _).symm))).elim
  · exact congrArg Subtype.val e.symm

theorem onLine_injective : Function.Injective onLine := by
  intro L M he
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · simp [hx]
  change (⟨x,hx⟩ : P) ∈ onLine L ↔ (⟨x,hx⟩ : P) ∈ onLine M
  rw [he]

noncomputable def lines : Space.Line 3 K ≃ {s : Set P // Line s} :=
  Equiv.ofBijective (fun L => ⟨onLine L, isLine L⟩)
    ⟨fun _ _ h => onLine_injective (congrArg Subtype.val h), by
      rintro ⟨s,hs⟩
      obtain ⟨L,hL⟩ := exists_line s hs
      exact ⟨L,Subtype.ext hL⟩⟩

theorem line_count : Nat.card {s : Set P // Line s} = 7 := by
  rw [← Nat.card_congr lines]
  have e := Space.lines (F := K) (n := 3) (by decide)
  rw [show Nat.card K = 2 from Nat.card_zmod 2] at e
  norm_num at e
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast e

theorem through_count (a : P) : Nat.card {s : {s : Set P // Line s} // a ∈ s.val} = 3 := by
  let e : Space.Through (point a) ≃ {s : {s : Set P // Line s} // a ∈ s.val} :=
    lines.subtypeEquiv fun L => (mem a L.val).symm
  rw [← Nat.card_congr e, Space.through (by decide), show Nat.card K = 2 from Nat.card_zmod 2]
  norm_num

theorem unique_line {a b : P} (hab : a ≠ b) : ∃! s : Set P, Line s ∧ a ∈ s ∧ b ∈ s := by
  obtain ⟨d,h⟩ := Space.line _ _ (point.injective.ne hab)
  let L : Space.Line 3 K := ⟨_,d⟩
  refine ⟨onLine L, ⟨isLine L,(mem a L.val).mpr le_sup_left,(mem b L.val).mpr le_sup_right⟩, ?_⟩
  rintro s ⟨hs,ha,hb⟩
  obtain ⟨M,rfl⟩ := exists_line _ hs
  exact congrArg onLine (Subtype.ext (h M ((mem a _).mp ha) ((mem b _).mp hb)))

theorem unique_meet {s t : Set P} (hs : Line s) (ht : Line t) (hne : s ≠ t) :
    ∃! a : P, a ∈ s ∧ a ∈ t := by
  obtain ⟨L,rfl⟩ := exists_line s hs
  obtain ⟨M,rfl⟩ := exists_line t ht
  obtain ⟨p,⟨hL,hM⟩,h⟩ := Space.meet L M (fun e => hne (congrArg onLine e))
  obtain ⟨a,rfl⟩ := point.surjective p
  refine ⟨a, ⟨(mem a _).mpr hL,(mem a _).mpr hM⟩, ?_⟩
  rintro b ⟨hb,hb'⟩
  exact point.injective (h _ ⟨(mem b _).mp hb, (mem b _).mp hb'⟩)

/-- The projective description, incidence axioms and four counts of the Fano plane. -/
def Incidence : Prop :=
  (∀ U : Submodule K V, finrank K U = 1 → ∃! a : P, ∀ x : V, x ∈ U ↔ x = 0 ∨ x = a.val) ∧
  (∀ a : P, ∃ U : Submodule K V, finrank K U = 1 ∧ a.val ∈ U) ∧
  (∀ s : Set P, Line s ↔ ∃! L : {U : Submodule K V // finrank K U = 2},
    ∀ x : P, x ∈ s ↔ x.val ∈ L.val) ∧
  (∀ L : {U : Submodule K V // finrank K U = 2}, Line {x : P | x.val ∈ L.val}) ∧
  (∀ a b : P, a ≠ b → ∃ c : P, c.val = a.val + b.val ∧ Line {a,b,c}) ∧
  Nat.card P = 7 ∧ Nat.card {s : Set P // Line s} = 7 ∧
  (∀ s : Set P, Line s → s.ncard = 3) ∧
  (∀ a : P, Nat.card {s : {s : Set P // Line s} // a ∈ s.val} = 3) ∧
  (∀ a b : P, a ≠ b → ∃! s : Set P, Line s ∧ a ∈ s ∧ b ∈ s) ∧
  (∀ s t : Set P, Line s → Line t → s ≠ t → ∃! a : P, a ∈ s ∧ a ∈ t)

theorem incidence : Incidence := by
  refine ⟨singleton, ?_, ?_, isLine, ?_, points, line_count, ?_, through_count,
    fun _ _ => unique_line, fun _ _ => unique_meet⟩
  · intro a
    exact ⟨(point a).submodule, (point a).finrank_submodule, (mem a _).mpr le_rfl⟩
  · intro s
    constructor
    · intro hs
      obtain ⟨L,rfl⟩ := exists_line s hs
      refine ⟨L,fun _ => Iff.rfl,fun M h => onLine_injective ?_⟩
      exact Set.ext fun x => (h x).symm
    · rintro ⟨L,h,-⟩
      rw [show s = onLine L from Set.ext h]
      exact isLine L
  · intro a b hab
    exact ⟨⟨_,sum_ne hab⟩, rfl, ⟨a,b,_,hab,rfl,rfl⟩⟩
  · intro s hs
    obtain ⟨L,rfl⟩ := exists_line s hs
    exact size L

end Arche.Lessons.Astra.LinearProjectiveSpace2.Plane
