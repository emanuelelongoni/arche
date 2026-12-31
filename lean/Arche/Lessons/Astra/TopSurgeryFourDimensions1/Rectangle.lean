import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Strips
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Straight

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rectangle
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

/-- The subfigure cut out by the nearest point projection. -/
def box (n : ℕ) : Set Plane := {x | 0 ≤ x.1 ∧ x.1 ≤ (n:ℝ) ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}
def rect (n : ℕ) := core n ∩ box n

/-- All the edges, including the vertical segment when n=0. -/
def graph (n : ℕ) : Set Plane :=
  {x | x ∈ box n ∧ ∀ j : Fin n, 1/2 ≤ rho (some j) x}

lemma full {q : Plane} (h : q ∈ box n) (m : ∀ i : Fin n, 1/6 ≤ rho (some i) q) :
    q ∈ rect n := by
  refine ⟨?_,h⟩
  rintro (_|i)
  · obtain ⟨a,b,c,d⟩ := h
    exact (outside _ _).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simpa [coreGap,gap,sign,coreRad] using m i

lemma graph_rect (n : ℕ) : graph n ⊆ rect n :=
  fun _ h => full h.1 (fun i => le_trans (by norm_num) (h.2 i))

lemma horiz {u v : ℝ} (a : 0 ≤ u) (b : u ≤ (n:ℝ)) (m : v = 0 ∨ v = 1) :
    (u,v) ∈ graph n := by
  refine ⟨⟨a,b,?_,?_⟩,?_⟩
  · rcases m with rfl|rfl <;> norm_num
  · rcases m with rfl|rfl <;> norm_num
  intro i
  rw [rho_some]
  apply le_max_of_le_right
  rcases m with rfl|rfl <;> norm_num

lemma vert {j : ℕ} (a : j ≤ n) {v : ℝ} (b : 0 ≤ v) (d : v ≤ 1) :
    ((j:ℝ),v) ∈ graph n := by
  refine ⟨⟨by positivity,by dsimp only; exact_mod_cast a,b,d⟩,?_⟩
  intro i
  rw [rho_some]
  apply le_max_of_le_left
  dsimp only
  rcases le_or_gt j i.val with l|l
  · have m : (j:ℝ) ≤ i.val := by exact_mod_cast l
    exact le_trans (by linarith) (neg_le_abs _)
  · have m : (i.val:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt l
    exact le_trans (by linarith) (le_abs_self _)

lemma in_cell {j : Fin n} {q : graph n} (a : (j.val:ℝ) < q.val.1)
    (b : q.val.1 < (j.val:ℝ)+1) : q.val.2 = 0 ∨ q.val.2 = 1 := by
  have h := q.property.2 j
  rw [rho_some,le_max_iff] at h
  have k := h.resolve_left (not_le_of_gt (abs_lt.mpr ⟨by linarith,by linarith⟩))
  obtain ⟨_,_,u,v⟩ := q.property.1
  by_contra! p
  apply k.not_gt
  exact abs_lt.mpr ⟨by linarith [u.lt_of_ne (Ne.symm p.1)],by linarith [v.lt_of_ne p.2]⟩

lemma grid (q : graph n) : (∃ j : ℕ, j ≤ n ∧ q.val.1 = j) ∨
    ∃ j : Fin n, (j.val:ℝ) < q.val.1 ∧ q.val.1 < (j.val:ℝ)+1 := by
  obtain ⟨u,v,_⟩ := q.property.1
  let k := ⌊q.val.1⌋₊
  have h : (k:ℝ) ≤ q.val.1 := Nat.floor_le u
  rcases h.eq_or_lt with l|l
  · exact .inl ⟨k,by exact_mod_cast (h.trans v),l.symm⟩
  have left : k < n := by exact_mod_cast (lt_of_lt_of_le l v)
  exact .inr ⟨⟨k,left⟩,l,Nat.lt_floor_add_one _⟩

def zero (n : ℕ) : graph n := ⟨(0,0),horiz le_rfl (by positivity) (.inl rfl)⟩
def inRect (n : ℕ) : C(graph n,rect n) := ContinuousMap.inclusion (graph_rect n)
def inCore (n : ℕ) : C(rect n,core n) := ContinuousMap.inclusion inter_subset_left
def embed (n : ℕ) := (inCore n).comp (inRect n)

def limitTo (b x : ℝ) := min b (max 0 x)
def nearest (n : ℕ) (q : Plane) := (limitTo n q.1,limitTo 1 q.2)
def approach (z : unitInterval × core n) := Path.segment z.2.val (nearest n z.2.val) z.1

lemma limit_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    0 ≤ limitTo b x ∧ limitTo b x ≤ b :=
  ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩

lemma limit_same {b x : ℝ} (a : 0 ≤ x) (h : x ≤ b) : limitTo b x = x :=
  by rw [limitTo,max_eq_right a,min_eq_right h]

lemma approach_box (t : unitInterval) (q : core n) (h : q.val ∈ box n) :
    approach (t,q) = q.val := by
  obtain ⟨a,b,g,d⟩ := h
  have e : nearest n q.val = q.val := Prod.ext (limit_same a b) (limit_same g d)
  change Path.segment q.val (nearest n q.val) t = q.val
  rw [e,Path.segment_same]
  rfl

lemma middle (x y b : ℝ) (t : unitInterval) (a : 0 < y) (d : y < b)
    (h : mix t x (limitTo b x) = y) : x = y := by
  rcases lt_or_ge x 0 with l|l
  · have k : limitTo b x ≤ 0 := min_le_of_right_le (max_le le_rfl l.le)
    exact (a.not_ge (h ▸ mix_le t l.le k)).elim
  rcases le_or_gt x b with k|k
  · rwa [limit_same l k,mix_same] at h
  · have s : b ≤ limitTo b x := le_min le_rfl (le_max_of_le_right k.le)
    exact (d.not_ge (h ▸ le_mix t k.le s)).elim

lemma approach_mem (t : unitInterval) (q : core n) : approach (t,q) ∈ core n := by
  obtain ⟨a,b,d,e⟩ := bounds q
  rintro (_|i)
  · obtain ⟨v,w⟩ := limit_mem (by positivity : 0 ≤ (n:ℝ)) q.val.1
    obtain ⟨r,s⟩ := limit_mem zero_le_one q.val.2
    rw [outside,approach,coords_segment]
    exact ⟨le_mix t a (by dsimp [nearest]; linarith),mix_le t b (by dsimp [nearest]; linarith),
      le_mix t d (by dsimp [nearest]; linarith),mix_le t e (by dsimp [nearest]; linarith)⟩
  · by_contra! h
    obtain ⟨s,u,r,v⟩ := near_hole _ h.le
    obtain ⟨k,l⟩ := unit_bounds i
    have eq : q.val = approach (t,q) := by
      exact Prod.ext (middle q.val.1 _ (n:ℝ) t (by linarith) (by linarith)
        (by rw [approach,coords_segment];rfl)) (middle q.val.2 _ 1 t (by linarith) (by linarith)
        (by rw [approach,coords_segment];rfl))
    exact h.not_ge (eq ▸ q.property (some i))

@[fun_prop] lemma approach_cont (n : ℕ) : Continuous (approach (n := n)) := by
  have e : approach (n := n) = fun z : unitInterval × core n =>
      (mix z.1 z.2.val.1 (nearest n z.2.val).1,mix z.1 z.2.val.2 (nearest n z.2.val).2) :=
    funext fun _ => coords_segment _ _ _
  rw [e]
  unfold mix nearest limitTo
  fun_prop

def clamp (n : ℕ) : C(core n, rect n) := by
  have h (q : core n) : approach (1,q) ∈ rect n := by
    refine ⟨approach_mem _ _,?_⟩
    rw [approach,Path.target]
    exact ⟨(limit_mem (by positivity) _).1,(limit_mem (by positivity) _).2,limit_mem zero_le_one _⟩
  exact ⟨fun q => ⟨_,h q⟩,
    ((approach_cont n).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retract_box (x : rect n) : Bijective (FundamentalGroup.map (inCore n) x) :=
  retract_group (inCore n) (clamp n) (fun q => Subtype.ext (approach_box _ _ q.property.2))
    { toFun := fun z => ⟨_,approach_mem z.1 z.2⟩
      continuous_toFun := (approach_cont n).subtype_mk _
      map_zero_left := fun _ => Subtype.ext (Path.segment _ _).source
      map_one_left := fun _ => rfl } x (fun t => Subtype.ext (approach_box t _ x.property.2))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rectangle
