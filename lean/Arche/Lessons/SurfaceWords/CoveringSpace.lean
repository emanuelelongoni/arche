import Arche.Lessons.SurfaceWords.CoveringComplex
import Arche.Lessons.SurfaceWords.Realisation
import Mathlib.Topology.Covering.Basic

/-! The complex of the copies is a covering of `|K|` (`covering`): over the star of a vertex `v`, the points
whose coordinate `v` is positive, it consists of the stars of the points over `v`. `connected_graph`: if
the space of a complex is connected, so is its graph. This is used in Steps 1 and 3 of top.surfaces.coverings.proof. -/

open Set Topology
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
open Arche.Lessons.SurfaceWords.Realisation Arche.Lessons.SurfaceWords.CoveringComplex
namespace Arche.Lessons.SurfaceWords.CoveringSpace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- If `|K|` is connected, the graph of `K` is connected. -/
theorem connected_graph {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}
    (down : ∀ s ∈ K, ∀ t ⊆ s, t ≠ ∅ → t ∈ K) (vertex : ∀ v, {v} ∈ K) [ConnectedSpace (Real K)] :
    (graph K).Connected := by
  have single (v : V) : (Pi.single v 1 : V → ℝ) ∈ Real K := by
    refine ⟨fun w => ?_, by simp, by rw [supp_single]; exact vertex v⟩
    rw [Pi.single_apply]; split_ifs <;> simp
  have ne : Nonempty V := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (Real K))
    exact ⟨(supp_nonempty y.2.2.1).choose⟩
  refine { preconnected := fun v w => ?_, nonempty := ne }
  -- the sum of the coordinates in the part of `v` is 0 or 1
  let f : Real K → ℝ := fun y => ∑ u, if (graph K).Reachable v u then (y : V → ℝ) u else 0
  have cf : Continuous f := continuous_finsetSum _ fun u _ => by
    have : Continuous fun y : Real K => (y : V → ℝ) u := (continuous_apply u).comp continuous_subtypeVal
    split_ifs
    exacts [this, continuous_const]
  have two (y : Real K) : f y = 0 ∨ f y = 1 := by
    have out {u : V} (hu : u ∉ supp (y : V → ℝ)) : (y : V → ℝ) u = 0 :=
      le_antisymm (not_lt.mp fun k => hu (mem_supp.mpr k)) (y.2.1 u).1
    have near {u u' : V} (hu : u ∈ supp (y : V → ℝ)) (hu' : u' ∈ supp (y : V → ℝ)) : (graph K).Reachable u u' := by
      by_cases e : u = u'
      · rw [e]
      · exact (show (graph K).Adj u u' from ⟨e, down _ y.2.2.2 _ (by simp [Finset.insert_subset_iff, hu, hu']) (by simp)⟩).reachable
    obtain ⟨u, hu⟩ := supp_nonempty y.2.2.1
    by_cases h : (graph K).Reachable v u
    · right
      rw [← y.2.2.1]
      refine Finset.sum_congr rfl fun u' _ => ?_
      by_cases hu' : u' ∈ supp (y : V → ℝ)
      · rw [ite_eq_left (h.trans (near hu hu'))]
      · rw [out hu', ite_self]
    · left
      refine Finset.sum_eq_zero fun u' _ => ?_
      by_cases hu' : u' ∈ supp (y : V → ℝ)
      · rw [ite_eq_right fun k => h (k.trans (near hu' hu))]
      · rw [out hu', ite_self]
  have clopen : IsClopen (f ⁻¹' {1}) := by
    refine ⟨isClosed_singleton.preimage cf, ?_⟩
    have : f ⁻¹' {1} = f ⁻¹' Ioi (1 / 2) := by
      ext y
      rcases two y with h | h
      · simp [h]
      · simp [h]; norm_num
    rw [this]; exact isOpen_Ioi.preimage cf
  have at' (u : V) : f ⟨Pi.single u 1, single u⟩ = if (graph K).Reachable v u then 1 else 0 := by
    change (∑ u', if (graph K).Reachable v u' then (Pi.single u 1 : V → ℝ) u' else 0) = _
    rw [Finset.sum_eq_single u (fun u' _ h => by simp [h]) (by simp)]; simp
  have all := clopen.eq_univ ⟨⟨Pi.single v 1, single v⟩, by
    change f _ = 1; rw [at', ite_eq_left (SimpleGraph.Reachable.refl v)]⟩
  have : f ⟨Pi.single w 1, single w⟩ = 1 := by
    have : (⟨Pi.single w 1, single w⟩ : Real K) ∈ f ⁻¹' {1} := all ▸ mem_univ _
    exact this
  rw [at'] at this
  by_contra h
  rw [ite_eq_right h] at this
  exact zero_ne_one this

variable {V : Type*} [DecidableEq V] {K : Finset (Finset V)} {Fib : V → Type*}
variable [Fintype V] [∀ v, Fintype (Fib v)] {τ : Transport K Fib}

omit [DecidableEq V] in
/-- The coordinates of the image are the sums over the points above a vertex. -/
def push (y : (Σ v, Fib v) → ℝ) (v : V) : ℝ := ∑ x, y ⟨v, x⟩

omit [DecidableEq V] in
lemma zero_of {s : Finset (Σ v, Fib v)} {y : (Σ v, Fib v) → ℝ} (h : y ∈ Simplex s) {a} (ha : a ∉ supp y) : y a = 0 :=
  le_antisymm (not_lt.mp fun k => ha (mem_supp.mpr k)) (h.1 a)

/-- A point over a vertex of a simplex is the only one over this vertex. -/
lemma push_eq {s : Finset (Σ v, Fib v)} (hs : s ∈ total τ) {y : (Σ v, Fib v) → ℝ} (h : y ∈ Simplex s)
    {a : Σ v, Fib v} (ha : a ∈ s) : push y a.1 = y a := by
  unfold push
  rw [Finset.sum_eq_single a.2]
  · intro x _ hx
    refine zero_of h fun k => hx ?_
    have := inj_on hs (h.2.2 k) ha rfl
    obtain ⟨v, u⟩ := a
    exact eq_of_heq (Sigma.mk.inj this).2
  · exact fun k => absurd (Finset.mem_univ _) k

lemma push_supp {y : (Σ v, Fib v) → ℝ} (h0 : ∀ a, 0 ≤ y a) : supp (push y) = (supp y).image Sigma.fst := by
  ext v
  rw [mem_supp, Finset.mem_image]
  unfold push
  rw [Finset.sum_pos_iff_of_nonneg fun x _ => h0 _]
  constructor
  · rintro ⟨x, -, hx⟩; exact ⟨⟨v, x⟩, mem_supp.mpr hx, rfl⟩
  · rintro ⟨⟨w, x⟩, hx, rfl⟩; exact ⟨x, Finset.mem_univ _, mem_supp.mp hx⟩

omit [DecidableEq V] in
lemma push_sum (y : (Σ v, Fib v) → ℝ) : ∑ v, push y v = ∑ a, y a := (Fintype.sum_sigma _).symm

lemma simplex_of {W : Type*} [DecidableEq W] [Fintype W] {L : Finset (Finset W)} {y : W → ℝ} (h : y ∈ Real L) :
    y ∈ Simplex (supp y) := ⟨fun a => (h.1 a).1, h.2.1, subset_rfl⟩

lemma real_of {W : Type*} [DecidableEq W] [Fintype W] {L : Finset (Finset W)} {y : W → ℝ} (h0 : ∀ a, 0 ≤ y a)
    (h1 : ∑ a, y a = 1) (h : supp y ∈ L) : y ∈ Real L :=
  ⟨fun a => ⟨h0 a, simplex_le (s := supp y) ⟨h0, h1, subset_rfl⟩ a⟩, h1, h⟩

lemma push_mem {y : (Σ v, Fib v) → ℝ} (h : y ∈ Real (total τ)) : push y ∈ Real K := by
  refine real_of (fun v => Finset.sum_nonneg fun x _ => (h.1 _).1) (by rw [push_sum]; exact h.2.1) ?_
  rw [push_supp fun a => (h.1 a).1]
  exact (mem_total.mp h.2.2).2.1

variable (τ) in
/-- The map `|L| → |K|`. -/
def P (y : Real (total τ)) : Real K := ⟨push y, push_mem (τ := τ) y.2⟩

variable (τ) in
/-- The copy of a point near the vertex `a`. -/
def pull (a : Σ v, Fib v) (z : V → ℝ) (b : Σ v, Fib v) : ℝ :=
  if (a.1 = b.1 ∨ (graph K).Adj a.1 b.1) ∧ τ.t a.1 b.1 a.2 = b.2 then z b.1 else 0

omit [DecidableEq V] [Fintype V] in
lemma continuous_push : Continuous (push : ((Σ v, Fib v) → ℝ) → V → ℝ) := by unfold push; fun_prop
lemma continuous_P : Continuous (P τ) := (continuous_push.comp continuous_subtypeVal).subtype_mk _
omit [Fintype V] [∀ v, Fintype (Fib v)] in
lemma continuous_pull (a : Σ v, Fib v) : Continuous (pull τ a) := by
  refine continuous_pi fun b => ?_
  unfold pull; split_ifs <;> fun_prop

/-- The vertices of a simplex at `v`. -/
lemma near (s : IsSurface K) {z : V → ℝ} (hz : z ∈ Real K) {v w : V} (hv : 0 < z v) (hw : 0 < z w) :
    v = w ∨ (graph K).Adj v w := by
  by_cases e : v = w
  · exact Or.inl e
  · exact Or.inr ⟨e, s.down _ hz.2.2 _ (by simp [Finset.insert_subset_iff, mem_supp, hv, hw]) (by simp)⟩

lemma push_pull (s : IsSurface K) {z : V → ℝ} (hz : z ∈ Real K) {a : Σ v, Fib v} (ha : 0 < z a.1) :
    push (pull τ a z) = z := by
  funext w
  unfold push
  rw [Finset.sum_eq_single (τ.t a.1 w a.2)]
  · unfold pull
    by_cases hw : 0 < z w
    · rw [ite_eq_left ⟨near s hz ha hw, rfl⟩]
    · have : z w = 0 := le_antisymm (not_lt.mp hw) (hz.1 w).1
      simp [this]
  · intro x _ hx
    exact ite_eq_right fun h => hx h.2.symm
  · exact fun k => absurd (Finset.mem_univ _) k

lemma pull_mem (s : IsSurface K) {z : V → ℝ} (hz : z ∈ Real K) {a : Σ v, Fib v} (ha : 0 < z a.1) :
    pull τ a z ∈ Real (total τ) := by
  refine real_of (fun b => ?_) (by rw [← push_sum, push_pull s hz ha]; exact hz.2.1) ?_
  · unfold pull; split_ifs
    exacts [(hz.1 _).1, le_rfl]
  · have : supp (pull τ a z) = lift τ (supp z) a.1 a.2 := by
      ext b
      rw [mem_supp]
      simp only [lift, Finset.mem_image, mem_supp]
      unfold pull
      constructor
      · intro h
        split_ifs at h with k
        · exact ⟨b.1, h, by rw [k.2]⟩
        · exact absurd h (lt_irrefl _)
      · rintro ⟨w, hw, rfl⟩
        rw [ite_eq_left ⟨near s hz ha hw, rfl⟩]; exact hw
    rw [this]
    exact (lift_mem s hz.2.2 (mem_supp.mpr ha) a.2).1

lemma pull_push (s : IsSurface K) {y : (Σ v, Fib v) → ℝ} (h : y ∈ Real (total τ)) {a : Σ v, Fib v} (ha : 0 < y a) :
    pull τ a (push y) = y := by
  have sy := simplex_of h
  have tr := (mem_total.mp h.2.2).2.2
  funext b
  unfold pull
  by_cases hb : b ∈ supp y
  · have ha := mem_supp.mpr ha
    rw [push_eq h.2.2 sy hb, ite_eq_left]
    refine ⟨near s (push_mem h) ?_ ?_, tr a ha b hb⟩
    · rw [push_eq h.2.2 sy ha]; exact mem_supp.mp ha
    · rw [push_eq h.2.2 sy hb]; exact mem_supp.mp hb
  · rw [zero_of sy hb]
    split_ifs with k
    · by_contra ne
      have pos : 0 < push y b.1 := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => (h.1 _).1) (Ne.symm ne)
      have := mem_supp.mpr pos
      rw [push_supp fun a => (h.1 a).1] at this
      obtain ⟨c, hc, e⟩ := Finset.mem_image.mp this
      have t := tr a (mem_supp.mpr ha) c hc
      apply hb
      obtain ⟨w, x⟩ := b
      obtain ⟨w', x'⟩ := c
      obtain rfl : w' = w := e
      dsimp only at t k
      rwa [← k.2, t]
    · rfl

variable (τ) in
/-- The space of the complex of the copies is a covering of `|K|`, with the points `Fib v` over each point near
the vertex `v`. -/
lemma even (s : IsSurface K) (z : Real K) {v : V} (hv : 0 < (z : V → ℝ) v) :
    letI : TopologicalSpace (Fib v) := ⊥
    IsEvenlyCovered (P τ) z (Fib v) := by
  let : TopologicalSpace (Fib v) := ⊥
  have : DiscreteTopology (Fib v) := ⟨rfl⟩
  have cv : Continuous fun z : Real K => (z : V → ℝ) v := (continuous_apply v).comp continuous_subtypeVal
  have ov : IsOpen {z : Real K | 0 < (z : V → ℝ) v} := isOpen_lt continuous_const cv
  -- the point over `v`
  have ex (y : P τ ⁻¹' {z : Real K | 0 < (z : V → ℝ) v}) : ∃ x : Fib v, 0 < (y.1 : (Σ v, Fib v) → ℝ) ⟨v, x⟩ := by
    have : v ∈ supp (push (y.1 : (Σ v, Fib v) → ℝ)) := mem_supp.mpr y.2
    rw [push_supp fun a => (y.1.2.1 a).1] at this
    obtain ⟨⟨w, x⟩, h, rfl⟩ := Finset.mem_image.mp this
    exact ⟨x, mem_supp.mp h⟩
  choose sh hs using ex
  have uniq (y) (x : Fib v) (h : 0 < (y.1 : (Σ v, Fib v) → ℝ) ⟨v, x⟩) : sh y = x := by
    have := inj_on y.1.2.2.2 (mem_supp.mpr (hs y)) (mem_supp.mpr h) rfl
    exact eq_of_heq (Sigma.mk.inj this).2
  refine ⟨this, _, hv, ov, ov.preimage continuous_P, ?_⟩
  refine ⟨{ toFun := fun y => (⟨P τ y.1, y.2⟩, sh y),
            invFun := fun u => ⟨⟨pull τ ⟨v, u.2⟩ (u.1.1 : V → ℝ), pull_mem s u.1.1.2 u.1.2⟩, ?_⟩,
            left_inv := fun y => ?_,
            right_inv := fun u => ?_,
            continuous_toFun := ?_,
            continuous_invFun := ?_ }, fun y => rfl⟩
  · change 0 < push (pull τ ⟨v, u.2⟩ (u.1.1 : V → ℝ)) v
    rw [push_pull s u.1.1.2 u.1.2]; exact u.1.2
  · exact Subtype.ext (Subtype.ext (pull_push s y.1.2 (hs y)))
  · obtain ⟨⟨z, hz⟩, x⟩ := u
    refine Prod.ext (Subtype.ext (Subtype.ext (push_pull s z.2 hz))) (uniq _ _ ?_)
    change 0 < pull τ ⟨v, x⟩ (z : V → ℝ) ⟨v, x⟩
    unfold pull
    rw [ite_eq_left ⟨Or.inl rfl, τ.refl v x⟩]
    exact hz
  · refine ((continuous_P.comp continuous_subtypeVal).subtype_mk _).prodMk ?_
    refine continuous_discrete_rng.mpr fun x => ?_
    have : sh ⁻¹' {x} = {y | 0 < (y.1 : (Σ v, Fib v) → ℝ) ⟨v, x⟩} := by
      ext y
      exact ⟨fun h => by have h : sh y = x := h; exact h ▸ hs y, uniq y x⟩
    rw [this]
    exact isOpen_lt continuous_const ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_prod_of_discrete_right.mpr fun x => ?_
    exact (continuous_pull ⟨v, x⟩).comp (continuous_subtypeVal.comp continuous_subtypeVal)

variable (τ) in
theorem covering (s : IsSurface K) : IsCoveringMap (P τ) := fun z => by
  obtain ⟨v, hv⟩ := supp_nonempty z.2.2.1
  let : TopologicalSpace (Fib v) := ⊥
  exact (even τ s z (mem_supp.mp hv)).to_isEvenlyCovered_preimage

variable (τ) in
/-- The number of sheets. -/
theorem card_fibre (s : IsSurface K) {d : ℕ} (hd : ∀ v, Fintype.card (Fib v) = d) (z : Real K) :
    Nat.card (P τ ⁻¹' {z}) = d := by
  obtain ⟨v, hv⟩ := supp_nonempty z.2.2.1
  let : TopologicalSpace (Fib v) := ⊥
  have : DiscreteTopology (Fib v) := ⟨rfl⟩
  rw [← Nat.card_congr (even τ s z (mem_supp.mp hv)).fiberHomeomorph.toEquiv, Nat.card_eq_fintype_card, hd]

end
end Arche.Lessons.SurfaceWords.CoveringSpace
