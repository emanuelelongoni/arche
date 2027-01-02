import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Slice

/-! The label of each lozenge is the vertical edge of its unique up triangle. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Tags

open Finset Shared Labels Concentration Pairs Bijection
open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri
open scoped Classical Topology
noncomputable section

variable {n t : ℕ} {p q : Tag} {T : Hex n}

theorem face_injective (n : ℕ) : Function.Injective (face n) := right_inj n

theorem up_iff {d : Finset Tri} (hd : d ∈ T.val) :
    ∃! p : Tag, valid n p ∧ face n p ∈ d := by
  obtain ⟨x,y,h⟩ : ∃ x y, ∀ u v, up u v ∈ d ↔ u = x ∧ v = y := by
    rcases T.property.lozenge d hd with a|b|c
    · obtain ⟨x,y,e⟩ := (kindA d).mp a
      exact ⟨x,y,fun u v => (lozA_eq e u v).1⟩
    · obtain ⟨x,y,e⟩ := (kindB d).mp b
      exact ⟨x,y,fun u v => (lozB_eq e u v).1⟩
    · obtain ⟨x,y,e⟩ := (kindC d).mp c
      exact ⟨x,y,fun u v => (lozC_eq e u v).1⟩
  have hm := (h x y).mpr ⟨rfl,rfl⟩
  have hi := T.property.inside d hd _ hm
  let p : Tag := ((x+n).toNat,x+y)
  have he : face n p = up x y := by
    rw [inside_up] at hi
    simp only [face,p,Tri.up.injEq]
    omega
  refine ⟨p,⟨by rwa [valid,he],by rwa [he]⟩,?_⟩
  intro q hq
  apply face_injective n
  rw [he]
  exact Tri.up.injEq _ _ _ _ |>.mpr ((h _ _).mp hq.2)

/-- The up triangles in the hexagon index the tiles bijectively. -/
def tilesByTag (T : Hex n) : {p : Tag // valid n p} ≃ ↥T.val where
  toFun p := ⟨_,(T.property.cover _ p.property).exists.choose_spec.1⟩
  invFun d := ⟨_,(up_iff (T := T) d.property).exists.choose_spec.1⟩
  left_inv p := Subtype.ext ((up_iff (T := T) (T.property.cover _ p.property).exists.choose_spec.1).unique
    (up_iff (T := T) (T.property.cover _ p.property).exists.choose_spec.1).exists.choose_spec ⟨p.property,(T.property.cover _ p.property).exists.choose_spec.2⟩)
  right_inv d := Subtype.ext ((T.property.cover _
    (up_iff (T := T) d.property).exists.choose_spec.1).unique
      (T.property.cover _ (up_iff (T := T) d.property).exists.choose_spec.1).exists.choose_spec ⟨d.property,(up_iff (T := T) d.property).exists.choose_spec.2⟩)

theorem orientation (T : Hex n) (p : {p : Tag // valid n p}) :
    upright n p.val T = 1 ↔ Kind eb (tilesByTag T p).val := by
  let d := (tilesByTag T p).val
  have hd : d ∈ T.val := (tilesByTag T p).property
  have hf : face n p.val ∈ d := (T.property.cover _ p.property).exists.choose_spec.2
  rw [upright,kindB]
  split
  · rename_i h
    refine iff_of_true rfl ⟨_,_,T.property.same hd h _ hf ?_⟩
    simp [face,lozB]
  · rename_i h
    refine iff_of_false zero_ne_one ?_
    rintro ⟨u,v,e⟩
    have hc := (lozB_eq e _ _).1.mp hf
    apply h
    rw [hc.1,hc.2,← e]
    exact hd

/-- At every valid tag, exactly one of the vertical diagonal and the walker
occurs. This includes the extreme left line, where every place is occupied. -/
theorem complement (hn : 0 < n) (hp : valid n p) (T : Hex n) :
    upright n p T = 1 - (if p.2 ∈ Columns.walker_positions n p.1 T.val then (1:ℝ) else 0) := by
  obtain ⟨slot,ht⟩ := (right_inside (a := n) (b := n) (c := n) p).mp hp
  have iff : p.2 ∈ Columns.walker_positions n p.1 T.val ↔
      ∃ i : Fin n, p = point (follow hn hn T) p.1 i := by
    simp only [Columns.walker_positions,mem_image,mem_univ,true_and,at_point hn hn T p.1 ht.le]
    exact exists_congr fun i => ⟨fun h => Prod.ext rfl h.symm,
      fun h => (congrArg Prod.snd h).symm⟩
  simp only [upright, iff]
  split_ifs with h h'
  · obtain ⟨i,hi⟩ := h'
    have hw := pair_in hn hn T (Pairing.step (r := follow hn hn T) _ ht i)
    rw [← hi] at hw
    have eq := T.property.same h hw (right n p) (by simp [right,lozB]) (right_mem.mpr rfl)
    rw [← tile_hole] at eq
    have ne := left_mem.mp (by rw [← eq]; exact left_mem.mpr rfl :
      left n p ∈ tile n p (point (follow hn hn T) (p.1+1) i))
    have impossible : p.1 = p.1+1 := congrArg Prod.fst ne
    omega
  · ring
  · ring
  · exact (h (pair_in hn hn T (Pairing.hole p slot (not_exists.mp (by assumption))))).elim

def places (W : Finset Tag) (t : ℕ) := (line W t).image Prod.snd

theorem on_line (hn : 0 < n) {W : Finset Tag} (hW : ∀ p ∈ W, valid n p)
    (t : ℕ) (T : Hex n) :
    count (line W t) (upright n) T =
      ((line W t).card : ℝ) - hits t ↑(places W t) T := by
  let X := Columns.walker_positions n t T.val
  have he (p : Tag) (hp : p ∈ line W t) :
      upright n p T = 1 - (if p.2 ∈ X then (1:ℝ) else 0) := by
    obtain ⟨hw,ht⟩ := mem_filter.mp hp
    rw [complement hn (hW p hw) T,ht]
  have hi : Set.InjOn Prod.snd (↑(line W t) : Set Tag) := by
    intro p hp q hq h
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  rw [count,sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  have hh : hits t ↑(places W t) T = ((places W t).filter (· ∈ X)).card := by
    simp only [hits,mem_coe,filter_mem_eq_inter,X,inter_comm]
  rw [hh,card_filter]
  push_cast
  exact (sum_image (f := fun x => if x ∈ X then (1:ℝ) else 0) hi).symm

theorem fluctuation (hn : 0 < n) {W : Finset Tag} (hW : ∀ p ∈ W, valid n p)
    (t : ℕ) (ht : t ∈ lines W) :
    var (count (line W t) (upright n)) ≤ (line W t).card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  have h := (Slice.on_line (hW p hp)).1
  obtain ⟨fin,ne⟩ := Uniform.sample n hn
  let _ := Fintype.ofFinite (Hex n)
  rw [funext (on_line hn hW p.1),var_const_sub]
  refine (Uniform.fluctuations hn h.le (↑(places W p.1))).trans ?_
  change avg (fun T : Hex n => (hits p.1 ↑(places W p.1) T : ℝ)) ≤ _
  rw [← avg_const (Ω := Hex n) ((line W p.1).card : ℝ)]
  apply avg_mono
  intro T
  have hl : hits p.1 ↑(places W p.1) T ≤ (places W p.1).card := by
    simp only [hits,mem_coe,filter_mem_eq_inter]
    exact card_le_card inter_subset_right
  exact_mod_cast hl.trans card_image_le

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Tags
