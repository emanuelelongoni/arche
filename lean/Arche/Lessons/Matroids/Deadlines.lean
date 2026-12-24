import Mathlib

namespace Arche.Lessons.Matroids.Deadlines
open Finset

variable {E : Type} [Fintype E] [DecidableEq E] (d : E → ℕ)
def feasible (S : Finset E) := ∃ day : E → ℕ, Set.InjOn day S ∧
  ∀ e ∈ S, 1 ≤ day e ∧ day e ≤ d e
def due (S : Finset E) (t : ℕ) := S.filter fun e => d e ≤ t

omit [DecidableEq E] in
lemma schedule (S : Finset E) : feasible d S ↔ ∀ t, (due d S t).card ≤ t := by
  constructor
  · rintro ⟨f,inj,h⟩ t
    have s : (due d S t).image f ⊆ Icc 1 t := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨hs,hd⟩ := mem_filter.mp he
      exact mem_Icc.mpr ⟨(h e hs).1,(h e hs).2.trans hd⟩
    have l := card_le_card s
    unfold due at l ⊢
    rw [card_image_iff.mpr (inj.mono (coe_subset.mpr (filter_subset _ _))),Nat.card_Icc] at l
    omega
  intro h
  let key := fun e => toLex (d e,(Fintype.equivFin E) e)
  let P := fun e => S.filter fun x => key x ≤ key e
  have strict {x y} (hy : y ∈ S) (lt : key x < key y) : (P x).card < (P y).card := by
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 lt.le⟩,?_⟩
    intro sub
    exact lt.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨hy,le_rfl⟩))).2
  refine ⟨fun e => (P e).card,?_,?_⟩
  · intro x hx y hy eq
    rcases lt_trichotomy (key x) (key y) with l|l|l
    · exact ((strict hy l).ne eq).elim
    · exact (Fintype.equivFin E).injective (congrArg (fun z => (ofLex z).2) l)
    exact ((strict hx l).ne eq.symm).elim
  intro e he
  refine ⟨card_pos.mpr ⟨e,mem_filter.mpr ⟨he,le_rfl⟩⟩,le_trans (card_le_card ?_) (h (d e))⟩
  intro x hx
  obtain ⟨hs,l⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hs,?_⟩
  by_contra! lt
  exact l.not_gt (Prod.Lex.left _ _ lt)

lemma exchange {A B : Finset E} (a : feasible d A) (b : feasible d B) (lt : A.card < B.card) :
    ∃ e ∈ B \ A, feasible d (insert e A) := by
  rw [schedule] at a b
  let L := B.sup d
  let T := (range (L+1)).filter fun t => (due d B t).card ≤ (due d A t).card
  have nz : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),(b 0).trans (Nat.zero_le _)⟩⟩
  let t := T.max' nz
  have lo := (mem_filter.mp (max'_mem T nz)).2
  have hi (u) (l : t < u) : (due d A u).card < (due d B u).card := by
    by_cases small : u ≤ L
    · by_contra! ne
      exact l.not_ge (le_max' T u (mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩))
    have eq : due d B u = B := filter_true_of_mem fun e he =>
      le_trans (le_sup (f := d) he) (by omega)
    rw [eq]
    exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) lt
  let atNext := fun S : Finset E => S.filter fun e => d e = t+1
  have count (S) : (due d S (t+1)).card = (due d S t).card + (atNext S).card := by
    rw [show due d S (t+1) = due d S t ∪ atNext S by
      ext; simp [due,atNext]; grind]
    exact card_union_of_disjoint (disjoint_left.mpr (by
      intro e he hf
      have := (mem_filter.mp he).2
      have := (mem_filter.mp hf).2
      omega))
  have more := hi (t+1) (by omega)
  rw [count,count] at more
  change (due d B t).card ≤ (due d A t).card at lo
  obtain ⟨e,he,ne⟩ := not_subset.mp (show ¬ atNext B ⊆ atNext A from
    fun s => by have := card_le_card s; omega)
  obtain ⟨hb,de⟩ := mem_filter.mp he
  have na : e ∉ A := fun ha => ne (mem_filter.mpr ⟨ha,de⟩)
  refine ⟨e,mem_sdiff.mpr ⟨hb,na⟩,(schedule d _).mpr ?_⟩
  intro u
  by_cases hu : u ≤ t
  · simpa [due,filter_insert,de,show ¬ t+1 ≤ u by omega] using a u
  have l := hi u (by omega)
  have eq : due d (insert e A) u = insert e (due d A u) := by
    simp [due,filter_insert,de,show t+1 ≤ u by omega]
  rw [eq,card_insert_of_notMem (by simp [due,na])]
  exact le_trans l (b u)

variable (w : E → ℝ)
noncomputable def high (A : Finset E) (v : ℝ) := A.filter fun e => v ≤ w e

omit [Fintype E] in
lemma dominate (pos : ∀ e, 0 ≤ w e) (A B : Finset E)
    (h : ∀ v, (high w B v).card ≤ (high w A v).card) :
    ∑ e ∈ B, w e ≤ ∑ e ∈ A, w e := by
  induction B using Finset.strongInductionOn generalizing A
  rename_i B ih
  ·
    rcases B.eq_empty_or_nonempty with rfl|b
    · simpa using sum_nonneg (s := A) (fun e _ => pos e)
    obtain ⟨y,hy,my⟩ := B.exists_max_image w b
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le
      (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,le_refl (w y)⟩⟩) (h (w y)))
    obtain ⟨ha,le⟩ := mem_filter.mp hx
    rw [← add_sum_erase B w hy,← add_sum_erase A w ha]
    apply add_le_add le
    apply ih _ (erase_ssubset hy)
    intro v
    by_cases l : v ≤ w y
    · have eq (S : Finset E) (e) (he : e ∈ S) (p : v ≤ w e) :
          (high w (S.erase e) v).card + 1 = (high w S v).card := by
        unfold high
        rw [filter_erase]
        exact card_erase_add_one (mem_filter.mpr ⟨he,p⟩)
      have := eq B y hy l
      have := eq A x ha (l.trans le)
      have := h v
      omega
    have z : high w (B.erase y) v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hb,p⟩ := mem_filter.mp he
      exact l (p.trans (my e (mem_erase.mp hb).2))
    simp [z]

-- Accepted tasks are exactly the feasible additions at their turn.
def greedy (order : E ≃ Fin (Fintype.card E)) (A : Finset E) :=
  (∀ i j, order i < order j → w j ≤ w i) ∧
  ∀ e, e ∈ A ↔ feasible d (insert e (A.filter fun x => order x < order e))

omit [Fintype E] [DecidableEq E] in
lemma hereditary {A B : Finset E} (s : A ⊆ B) (b : feasible d B) : feasible d A := by
  obtain ⟨f,i,h⟩ := b
  exact ⟨f,i.mono (coe_subset.mpr s),fun e he => h e (s he)⟩

/-- x.comb.matroids.deadlines.solution -/
theorem certificate (_hd : ∀ e, 1 ≤ d e) (pos : ∀ e, 0 ≤ w e)
    (order : E ≃ Fin (Fintype.card E)) (A : Finset E) (g : greedy d w order A) :
    feasible d ∅ ∧ (∀ X Y, X ⊆ Y → feasible d Y → feasible d X) ∧
    (∀ X Y, feasible d X → feasible d Y → X.card < Y.card →
      ∃ e ∈ Y \ X, feasible d (insert e X)) ∧ feasible d A ∧
    ∀ B, feasible d B → ∑ e ∈ univ \ A, w e ≤ ∑ e ∈ univ \ B, w e := by
  have z : feasible d ∅ := (schedule d _).mpr (by simp [due])
  have a : feasible d A := by
    rcases A.eq_empty_or_nonempty with h|h
    · rw [h]; exact z
    obtain ⟨e,he,m⟩ := A.exists_max_image order h
    apply hereditary d _ ((g.2 e).mp he)
    intro x hx
    rcases (m x hx).eq_or_lt with l|l
    · exact mem_insert.mpr (Or.inl (order.injective l))
    exact mem_insert_of_mem (mem_filter.mpr ⟨hx,l⟩)
  refine ⟨z,fun _ _ => hereditary d,fun _ _ => exchange d,a,?_⟩
  intro B b
  have l : ∑ e ∈ B, w e ≤ ∑ e ∈ A, w e := by
    apply dominate w pos
    intro v
    by_contra! lt
    obtain ⟨e,he,f⟩ := exchange d (hereditary d (filter_subset _ _) a)
      (hereditary d (filter_subset _ _) b) lt
    obtain ⟨hb,na⟩ := mem_sdiff.mp he
    have le := (mem_filter.mp hb).2
    apply na
    refine mem_filter.mpr ⟨(g.2 e).mpr (hereditary d (insert_subset_insert e ?_) f),le⟩
    intro x hx
    obtain ⟨ha,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,le.trans (g.1 x e p)⟩
  rw [sum_sdiff_eq_sub (subset_univ A),sum_sdiff_eq_sub (subset_univ B)]
  exact sub_le_sub_left l _

end Arche.Lessons.Matroids.Deadlines
