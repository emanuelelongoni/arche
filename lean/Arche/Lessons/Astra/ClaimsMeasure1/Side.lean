import Arche.Lessons.Games.IntegerSide

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsMeasure1.Side
set_option autoImplicit false

open Arche.Lessons.Games.IntegerSide
open Filter Set Topology

def closedBox (B : Box) : Set (ℝ × ℝ) :=
  Icc B.1.l B.1.r ×ˢ Icc B.2.l B.2.r
def openBox (B : Box) : Set (ℝ × ℝ) :=
  Ioo B.1.l B.1.r ×ˢ Ioo B.2.l B.2.r

private def near (x : ℝ) (d : Bool) (t : ℝ) := if d then x+t else x-t

private lemma offset (x c : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (x < c → x+t < c) ∧ (c < x → c < x-t) := by
  rcases lt_trichotomy x c with h|h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr h))] with t ht
    change t < c-x at ht
    constructor <;> intro <;> linarith
  · exact Eventually.of_forall fun _ => ⟨fun h' => (h'.ne h).elim,fun h' => (h'.ne h.symm).elim⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr h))] with t ht
    change t < x-c at ht
    constructor <;> intro <;> linarith

private lemma germ (s : Span) (x : ℝ) (d : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (side s x d = 1 ∧ near x d t ∈ Ioo s.l s.r) ∨
      (side s x d = 0 ∧ near x d t ∉ Icc s.l s.r) := by
  filter_upwards [self_mem_nhdsWithin,offset x s.l,offset x s.r] with t ht hl hr
  change 0 < t at ht
  cases d <;> simp only [side,near,Bool.false_eq_true,↓reduceIte,Set.mem_Ioo,Set.mem_Icc] <;>
    split_ifs <;> grind

private lemma local_box (B : Box) (x y : ℝ) (d e : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (quarter B x y d e = 1 ∧ (near x d t,near y e t) ∈ openBox B) ∨
      (quarter B x y d e = 0 ∧ (near x d t,near y e t) ∉ closedBox B) := by
  filter_upwards [germ B.1 x d,germ B.2 y e] with t h k
  simp only [openBox,closedBox,Set.mem_prod,quarter]
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases k with ⟨k,k'⟩|⟨k,k'⟩ <;> simp [h,k,h',k']

/-- The usual geometric hypotheses imply all four quarter-count identities,
including at corners where several tile boundaries meet. -/
theorem geometric (B : Box) (T : Finset Box)
    (cover : closedBox B = ⋃ b ∈ T, closedBox b)
    (disj : (T : Set Box).PairwiseDisjoint openBox) : Dissection B T := by
  classical
  intro x y d e
  have all := (eventually_all_finite T.finite_toSet).mpr (fun b _ => local_box b x y d e)
  obtain ⟨t,hb,ht⟩ := ((local_box B x y d e).and all).exists
  have sub (b : Box) : openBox b ⊆ closedBox b :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  rcases hb with ⟨hb,inside⟩|⟨hb,outside⟩
  · have cl := sub B inside
    rw [cover] at cl
    obtain ⟨b,hbT,hcl⟩ := Set.mem_iUnion₂.mp cl
    have inb := (ht b hbT).resolve_right (fun k => k.2 hcl)
    rw [sum_eq_single_of_mem b hbT, inb.1, hb]
    intro c hc ne
    exact ((ht c hc).resolve_left (fun k => Set.disjoint_left.mp (disj hc hbT ne) k.2 inb.2)).1
  · rw [hb]
    apply sum_eq_zero
    intro b hbT
    exact ((ht b hbT).resolve_left (fun k => outside (by
      rw [cover]
      exact Set.mem_iUnion₂.mpr ⟨b,hbT,sub b k.2⟩))).1

theorem certificate (B : Box) (T : Finset Box)
    (cover : closedBox B = ⋃ b ∈ T, closedBox b)
    (disj : (T : Set Box).PairwiseDisjoint openBox)
    (whole : ∀ b ∈ T, good b) : good B :=
  byChess (geometric B T cover disj) whole

end Arche.Lessons.Astra.ClaimsMeasure1.Side
