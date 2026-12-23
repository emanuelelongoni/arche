import Mathlib

namespace Arche.Lessons.Matroids.Greedy
open Finset
variable {E : Type} [LinearOrder E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

def Largest (I : Finset E → Prop) (X A : Finset E) :=
  A ⊆ X ∧ I A ∧ ∀ B, B ⊆ X → I B → B.card ≤ A.card

variable {A C : Finset E} {w : E → ℝ}

-- At x the current set is precisely the earlier members of the final output.
def Run (I : Finset E → Prop) (A : Finset E) :=
  ∀ x, x ∈ A ↔ I (insert x (A.filter (· < x)))

lemma independent (h : Rules I) (run : Run I A) : I A := by
  by_cases ne : A.Nonempty
  · obtain ⟨x,hx,max⟩ := exists_max_image A id ne
    have eq : insert x (A.filter (· < x)) = A := by
      ext y
      simp only [mem_insert,mem_filter]
      simp only [id_eq] at max
      grind
    exact eq ▸ (run x).mp hx
  rw [not_nonempty_iff_eq_empty.mp ne]
  exact h.empty

lemma blocked (run : Run I A) (h : Rules I) {x} (xa : x ∉ A) {P}
    (sub : A.filter (· < x) ⊆ P) (fit : I (insert x P)) : False :=
  xa ((run x).mpr (h.down (insert_subset_insert x sub) fit))

noncomputable def level (w : E → ℝ) (t : ℝ) (X : Finset E) := X.filter (fun x => t ≤ w x)

lemma filled (h : Rules I) (run : Run I A) (ord : Antitone w) (t : ℝ) (c : I C) :
    (level w t C).card ≤ (level w t A).card := by
  by_contra! lt
  obtain ⟨x,hx,fit⟩ := h.aug (h.down (filter_subset _ A) (independent h run))
    (h.down (filter_subset _ C) c) lt
  simp at hx
  have xa : x ∉ A := by grind
  apply blocked run h xa _ fit
  intro y hy
  obtain ⟨ya,yx⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ya,hx.1.2.trans (ord yx.le)⟩

-- Put the largest level back, with coefficient equal to its gap to the next.
lemma gaps (L : Finset ℝ) (nn : ∀ t ∈ L, 0 ≤ t) :
    ∃ d : ℝ → ℝ, (∀ t ∈ L, 0 ≤ d t) ∧
      ∀ x ∈ L, (∑ t ∈ L, if t ≤ x then d t else 0) = x := by
  induction L using Finset.induction_on_max with
  | empty => exact ⟨id,by simp,by simp⟩
  | insert a L lt ih =>
    obtain ⟨d,pos,tel⟩ := ih (fun t ht => nn t (mem_insert_of_mem ht))
    have na : a ∉ L := fun ha => (lt a ha).false
    have bound : ∑ t ∈ L, d t ≤ a := by
      by_cases ne : L.Nonempty
      · have k := tel _ (L.max'_mem ne)
        rw [sum_congr rfl (fun t ht => ite_eq_left (le_max' L t ht))] at k
        exact k.trans_le (lt _ (L.max'_mem ne)).le
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      exact nn a (by simp)
    let f := fun t => if t = a then a - ∑ z ∈ L, d z else d t
    have old : ∀ t ∈ L, f t = d t := fun t ht => ite_eq_right (lt t ht).ne
    refine ⟨f,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa [f] using sub_nonneg.mpr bound
      rw [old t ht]; exact pos t ht
    · intro x hx
      rw [sum_insert na]
      rcases mem_insert.mp hx with rfl|hx
      · rw [sum_congr rfl (fun t ht => (ite_eq_left (lt t ht).le).trans (old t ht))]
        simp [f]
      rw [ite_eq_right (lt x hx).not_ge,zero_add]
      exact (sum_congr rfl (fun t ht => by rw [old t ht])).trans (tel x hx)

omit [LinearOrder E] in
lemma layers (L : Finset ℝ) (d : ℝ → ℝ)
    (tel : ∀ x ∈ L, (∑ t ∈ L, if t ≤ x then d t else 0) = x)
    (X : Finset E) (sub : ∀ x ∈ X, w x ∈ L) :
    ∑ x ∈ X, w x = ∑ t ∈ L, d t * (level w t X).card := by
  calc
    _ = ∑ x ∈ X, ∑ t ∈ L, if t ≤ w x then d t else 0 :=
      sum_congr rfl fun x hx => (tel _ (sub x hx)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      simp [level,mul_comm]

/-- comb.matroids.greedy.proof-by-levels -/
theorem byLevels (h : Rules I) (run : Run I A) (ord : Antitone w)
    (nn : ∀ x, 0 ≤ w x) (c : I C) : ∑ x ∈ C, w x ≤ ∑ x ∈ A, w x := by
  let L := (A ∪ C).image w
  obtain ⟨d,pos,tel⟩ := gaps L (by rintro _ ht; obtain ⟨x,_,rfl⟩ := mem_image.mp ht; exact nn x)
  rw [layers L d tel C (fun x hx => mem_image_of_mem w (mem_union_right _ hx)),
      layers L d tel A (fun x hx => mem_image_of_mem w (mem_union_left _ hx))]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (by exact_mod_cast filled h run ord t c) (pos t ht)


def place (S : Finset E) := S.orderEmbOfFin (show S.card = S.card from rfl)

lemma earlier (S : Finset E) (i : Fin S.card) :
    (Iio i).map (place S).toEmbedding = S.filter (· < place S i) := by
  ext x
  rw [mem_map,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨orderEmbOfFin_mem S rfl j,(place S).strictMono (mem_Iio.mp hj)⟩
  · rintro ⟨xs,lt⟩
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (place S) by
      rw [place,range_orderEmbOfFin]; exact xs)
    exact ⟨j,mem_Iio.mpr ((place S).lt_iff_lt.mp lt),rfl⟩

lemma comparePlace (h : Rules I) (run : Run I A) (ord : Antitone w) (c : I C)
    (le : C.card ≤ A.card) (i : Fin C.card) :
    w (place C i) ≤ w (place A (Fin.castLE le i)) := by
  let j := Fin.castLE le i
  let P := A.filter (· < place A j)
  let Q := (Iic i).map (place C).toEmbedding
  have ps : P.card = i.val := by
    unfold P
    rw [← earlier,card_map,Fin.card_Iio]; rfl
  have qs : Q.card = i.val + 1 := by unfold Q; rw [card_map,Fin.card_Iic]
  have sub : Q ⊆ C := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem C rfl k
  by_contra! lt
  obtain ⟨x,hx,fit⟩ := h.aug (h.down (show P ⊆ A from filter_subset _ _) (independent h run))
    (h.down sub c) (by omega)
  obtain ⟨xq,xp⟩ := mem_sdiff.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_map.mp xq
  have before : place C k < place A j := by
    by_contra! after
    exact lt.not_ge ((ord ((place C).monotone (mem_Iic.mp hk))).trans (ord after))
  have xa : place C k ∉ A := fun ha => xp (mem_filter.mpr ⟨ha,before⟩)
  apply blocked run h xa _ fit
  intro y hy
  obtain ⟨ya,yx⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ya,yx.trans before⟩

/-- comb.matroids.greedy.proof-by-comparing-places -/
theorem byPlaces (h : Rules I) (run : Run I A) (ord : Antitone w)
    (nn : ∀ x, 0 ≤ w x) (c : I C) : ∑ x ∈ C, w x ≤ ∑ x ∈ A, w x := by
  have le : C.card ≤ A.card := by
    by_contra! lt
    obtain ⟨x,hx,i⟩ := h.aug (independent h run) c lt
    exact blocked run h (mem_sdiff.mp hx).2 (filter_subset _ _) i
  have enum (S : Finset E) : ∑ x ∈ S, w x = ∑ i, w (place S i) := by
    exact (congrArg (fun T => ∑ x ∈ T, w x) (map_orderEmbOfFin_univ S rfl).symm).trans
      (sum_map _ _ _)
  rw [enum C,enum A]
  calc
    _ ≤ ∑ i : Fin C.card, w (place A (Fin.castLE le i)) :=
      sum_le_sum fun i _ => comparePlace h run ord c le i
    _ = ∑ j ∈ univ.map (Fin.castLEEmb le), w (place A j) := (sum_map univ (Fin.castLEEmb le) (fun j => w (place A j))).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nn _

end Arche.Lessons.Matroids.Greedy
