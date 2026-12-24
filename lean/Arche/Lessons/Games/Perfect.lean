import Mathlib
import Arche.Lessons.Games.UniversalSpace

namespace Arche.Lessons.Games.Perfect
open UniversalSpace Set TopologicalSpace Function Filter Metric PiNat Cardinal
open scoped Topology Cardinal

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

lemma decompose {F : Set X} (hf : IsClosed F) :
    ∃ P C : Set X, _root_.Perfect P ∧ C.Countable ∧ Disjoint P C ∧ F = P ∪ C := by
  obtain ⟨b,hb,_,base⟩ := exists_countable_basis X
  let small := {U ∈ b | (U ∩ F).Countable}
  let V := ⋃ U ∈ small, U
  have op : IsOpen V := isOpen_biUnion fun _ h => base.isOpen h.1
  have ct : (V ∩ F).Countable := by
    simp only [V,iUnion_inter]
    exact Countable.biUnion (hb.mono (sep_subset _ _)) fun _ h => h.2
  refine ⟨F \ V,V ∩ F,⟨hf.sdiff op,preperfect_iff_nhds.mpr ?_⟩,ct,by grind,by grind⟩
  intro x hx E he
  obtain ⟨U,hu,xu,sub⟩ := base.mem_nhds_iff.mp he
  by_contra! h
  have few : U ∩ F ⊆ (V ∩ F) ∪ {x} := by
    intro y hy
    by_cases v : y ∈ V
    · exact Or.inl ⟨v,hy.2⟩
    exact Or.inr (h y ⟨sub hy.1,hy.2,v⟩)
  exact hx.2 (mem_biUnion ⟨hu,(ct.union (countable_singleton x)).mono few⟩ xu)

section
variable {Y : Type*} [MetricSpace Y] {P : Set Y}
abbrev Region (P : Set Y) := {U : Set Y // IsOpen U ∧ (U ∩ P).Nonempty}

lemma shrink (U : Region P) (n : ℕ) {x : Y} (hx : x ∈ U.val ∩ P)
    {V : Set Y} (hv : V ∈ 𝓝 x) :
    ∃ W : Region P, closure W.val ⊆ U.val ∩ V ∧
      ∀ a ∈ closure W.val, ∀ b ∈ closure W.val, dist a b ≤ scale (n+1) := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (U.property.1.mem_nhds hx.1) hv)
  let t := min r (scale (n+1)/2)
  have ht : 0 < t := by unfold t scale; positivity
  have inc : closure (ball x t) ⊆ closedBall x t := closure_ball_subset_closedBall
  refine ⟨⟨ball x t,isOpen_ball,x,mem_ball_self ht,hx.2⟩,
    inc.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans sub),?_⟩
  intro a ha b hb
  have l := (mem_closedBall.mp (inc ha)).trans (min_le_right _ _)
  have m := (mem_closedBall.mp (inc hb)).trans (min_le_right _ _)
  exact (dist_triangle_right a b x).trans ((add_le_add l m).trans (add_halves _).le)

lemma splitRegions (hp : _root_.Perfect P) (U : Region P) (n : ℕ) :
    ∃ c : Bool → Region P, (∀ i, closure (c i).val ⊆ U.val) ∧
      (∀ i, ∀ a ∈ closure (c i).val, ∀ b ∈ closure (c i).val, dist a b ≤ scale (n+1)) ∧
      Disjoint (closure (c false).val) (closure (c true).val) := by
  obtain ⟨x,hx⟩ := U.property.2
  obtain ⟨y,hy,ne⟩ := preperfect_iff_nhds.mp hp.2 x hx.2 _ (U.property.1.mem_nhds hx.1)
  obtain ⟨V,W,v,w,yv,xw,d⟩ := t2_separation ne
  obtain ⟨A,a,r⟩ := shrink U n hy (v.mem_nhds yv)
  obtain ⟨B,b,s⟩ := shrink U n hx (w.mem_nhds xw)
  exact ⟨fun i => if i then B else A, by
    rintro (_|_)
    · exact a.trans inter_subset_left
    · exact b.trans inter_subset_left, by rintro (_|_); exact r; exact s,
    d.mono (a.trans inter_subset_right) (b.trans inter_subset_right)⟩

lemma embed [CompleteSpace Y] (hp : _root_.Perfect P) (ne : P.Nonempty) :
    ∃ f : (ℕ → Bool) → P, Continuous f ∧ Injective f := by
  choose c sub small sep using splitRegions hp
  let u : List Bool → Region P := List.rec ⟨univ,isOpen_univ,by simpa using ne⟩
    (fun i l p => c p l.length i)
  let D := fun l => closure (u l).val ∩ P
  obtain ⟨f,hf,mem⟩ := treeLimit D (fun _ => isClosed_closure.inter hp.1)
    (fun l => (u l).property.2.mono (inter_subset_inter subset_closure Subset.rfl))
    (fun l i => inter_subset_inter ((sub (u l) l.length i).trans subset_closure) Subset.rfl)
    (fun l i a ha b hb => small (u l) l.length i a ha.1 b hb.1)
  refine ⟨fun y => ⟨f y,(mem y 0).2⟩,hf.subtype_mk _,?_⟩
  intro y z e
  have eq : f y = f z := congrArg Subtype.val e
  have same (n) : res y n = res z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a := (mem y (n+1)).1
      have b := (mem z (n+1)).1
      rw [eq,res_succ,ih] at a
      rw [res_succ] at b
      rw [res_succ,res_succ,ih]
      have d := disjoint_left.mp (sep (u (res z n)) (res z n).length)
      cases h : y n <;> cases k : z n <;> rw [h] at a <;> rw [k] at b
      · exact (d a b).elim
      · exact (d b a).elim
  funext n
  exact (List.cons.inj (show y n :: res y n = z n :: res z n from same (n+1))).1
end

lemma upper (F : Set X) [Nonempty X] : ∃ f : F → (ℕ → ℕ), Injective f := by
  obtain ⟨u,hu⟩ := exists_dense_seq X
  have approx (x : F) : ∃ a : ℕ → ℕ, Tendsto (u ∘ a) atTop (𝓝 x.val) := by
    obtain ⟨v,hv,t⟩ := mem_closure_iff_seq_limit.mp (hu x.val)
    choose a ha using hv
    exact ⟨a,by rwa [show u ∘ a = v from funext ha]⟩
  choose f h using approx
  exact ⟨f,fun x y e => Subtype.ext (tendsto_nhds_unique (h x) (by rw [e]; exact h y))⟩

/-- logic.games.perfect.proof -/
theorem cert {F : Set X} (hf : IsClosed F) :
    (∃ P C : Set X, _root_.Perfect P ∧ C.Countable ∧ Disjoint P C ∧ F = P ∪ C) ∧
    (∀ P : Set X, _root_.Perfect P → P.Nonempty →
      ∃ f : (ℕ → Bool) → P, Continuous f ∧ Injective f) ∧
    (F.Countable ∨ Nonempty (F ≃ ℝ)) := by
  have lower (P : Set X) (hp : _root_.Perfect P) (hn : P.Nonempty) :
      ∃ f : (ℕ → Bool) → P, Continuous f ∧ Injective f := by
    let := upgradeIsCompletelyMetrizable X
    exact embed hp hn
  refine ⟨decompose hf,lower,?_⟩
  obtain ⟨P,C,hp,hc,_,e⟩ := decompose hf
  rcases P.eq_empty_or_nonempty with h|h
  · left; simpa [e,h] using hc
  have : Nonempty X := h.to_subtype.map Subtype.val
  obtain ⟨f,_,hi⟩ := lower P hp h
  obtain ⟨g,hg⟩ := upper F
  obtain ⟨a⟩ : Nonempty (ℝ ≃ (ℕ → Bool)) := Cardinal.eq.mp (by
    rw [mk_real,← power_def,mk_bool,mk_nat]; rfl)
  obtain ⟨b⟩ : Nonempty ((ℕ → ℕ) ≃ ℝ) := Cardinal.eq.mp (by
    rw [mk_real,← power_def,mk_nat,aleph0_power_aleph0])
  have sub : P ⊆ F := e.symm ▸ subset_union_left
  obtain ⟨j,hj⟩ := (Embedding.schroeder_bernstein (b.injective.comp hg)
    ((Set.inclusion_injective sub).comp (hi.comp a.injective)))
  exact Or.inr ⟨Equiv.ofBijective j hj⟩

end Arche.Lessons.Games.Perfect
