import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Bases
import Mathlib.Tactic

open Set TopologicalSpace

namespace Arche.Lessons.Recognition.Sorgenfrey

/-- The points of the Sorgenfrey line: a copy of the real numbers. -/
@[ext] structure S where
  /-- the real number -/
  val : ℝ

/-- The half-open interval `[x,y)`. -/
def half (x y : ℝ) : Set S := {p | x ≤ p.val ∧ p.val < y}

/-- A set is open if with each point `x` it contains some `[x, x + ε)`. -/
instance : TopologicalSpace S where
  IsOpen O := ∀ x ∈ O, ∃ ε > 0, half x.val (x.val + ε) ⊆ O
  isOpen_univ := fun _ _ => ⟨1, one_pos, subset_univ _⟩
  isOpen_inter := by
    rintro O P hO hP x ⟨xO, xP⟩
    obtain ⟨ε, hε, h⟩ := hO x xO
    obtain ⟨δ, hδ, k⟩ := hP x xP
    refine ⟨min ε δ, lt_min hε hδ, fun y hy => ⟨h ⟨hy.1, ?_⟩, k ⟨hy.1, ?_⟩⟩⟩
    · linarith [hy.2, min_le_left ε δ]
    · linarith [hy.2, min_le_right ε δ]
  isOpen_sUnion := by
    rintro F hF x ⟨O, hO, xO⟩
    obtain ⟨ε, hε, h⟩ := hF O hO x xO
    exact ⟨ε, hε, h.trans (subset_sUnion_of_mem hO)⟩

/-- Normal, in the words of the statement. -/
def Normal (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ A B : Set Y, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

lemma isOpen_iff {O : Set S} : IsOpen O ↔ ∀ x ∈ O, ∃ ε > 0, half x.val (x.val + ε) ⊆ O := Iff.rfl

/-! ### Step 1 -/

lemma half_open (x y : ℝ) : IsOpen (half x y) := fun p hp =>
  ⟨y - p.val, sub_pos.mpr hp.2, fun q hq => ⟨hp.1.trans hq.1, by linarith [hq.2]⟩⟩

lemma half_closed (x y : ℝ) : IsClosed (half x y) := by
  refine ⟨fun p hp => ?_⟩
  by_cases h : x ≤ p.val
  · have k : y ≤ p.val := by
      by_contra k; exact hp ⟨h, not_le.mp k⟩
    exact ⟨1, one_pos, fun q hq hq' => absurd hq'.2 (k.trans hq.1).not_gt⟩
  · refine ⟨x - p.val, by linarith, fun q hq hq' => ?_⟩
    linarith [hq.2, hq'.1]

lemma hausdorff : T2Space S := by
  have key : ∀ p q : S, p.val < q.val →
      ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V := fun p q h =>
    ⟨half p.val q.val, half q.val (q.val + 1), half_open _ _, half_open _ _, ⟨le_rfl, h⟩,
      ⟨le_rfl, by linarith⟩, disjoint_left.mpr fun z h₁ h₂ => absurd h₁.2 h₂.1.not_gt⟩
  refine ⟨fun p q ne => ?_⟩
  rcases lt_or_gt_of_ne (fun e => ne (S.ext e)) with h | h
  · exact key p q h
  · obtain ⟨U, V, oU, oV, hq, hp, d⟩ := key q p h
    exact ⟨V, U, oV, oU, hp, hq, d.symm⟩

lemma normal : Normal S := by
  intro A B hA hB d
  have pickA : ∀ a ∈ A, ∃ ε > 0, half a.val (a.val + ε) ⊆ Bᶜ := fun a ha =>
    hB.isOpen_compl a (d.notMem_of_mem_left ha)
  have pickB : ∀ b ∈ B, ∃ ε > 0, half b.val (b.val + ε) ⊆ Aᶜ := fun b hb =>
    hA.isOpen_compl b (d.notMem_of_mem_right hb)
  choose! ε hε missB using pickA
  choose! δ hδ missA using pickB
  refine ⟨⋃ a ∈ A, half a.val (a.val + ε a), ⋃ b ∈ B, half b.val (b.val + δ b),
    isOpen_biUnion fun a _ => half_open _ _, isOpen_biUnion fun b _ => half_open _ _,
    fun a ha => mem_biUnion ha ⟨le_rfl, by linarith [hε a ha]⟩,
    fun b hb => mem_biUnion hb ⟨le_rfl, by linarith [hδ b hb]⟩, ?_⟩
  refine disjoint_left.mpr fun z h₁ h₂ => ?_
  obtain ⟨a, ha, za⟩ := mem_iUnion₂.mp h₁
  obtain ⟨b, hb, zb⟩ := mem_iUnion₂.mp h₂
  rcases le_total a.val b.val with h | h
  · exact missB a ha ⟨h, zb.1.trans_lt za.2⟩ hb
  · exact missA b hb ⟨h, za.1.trans_lt zb.2⟩ ha

/-! ### Step 2 -/

/-- The rational points. -/
def rationals : Set S := range fun q : ℚ => (⟨q⟩ : S)

lemma rationals_dense : Dense rationals := by
  refine dense_iff_inter_open.mpr fun O hO => ?_
  rintro ⟨x, hx⟩
  obtain ⟨ε, hε, h⟩ := hO x hx
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show x.val < x.val + ε by linarith)
  exact ⟨⟨q⟩, h ⟨h₁.le, h₂⟩, q, rfl⟩

/-- The open interval `(x,y)`. -/
def inner (x y : ℝ) : Set S := {p | x < p.val ∧ p.val < y}

lemma countable_subcover {ι : Type*} (O : ι → Set S) (hO : ∀ i, IsOpen (O i))
    (cover : ⋃ i, O i = univ) : ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, O i = univ := by
  let W : Set S := {p | ∃ x y i, p ∈ inner x y ∧ inner x y ⊆ O i}
  -- the intervals with rational ends
  let P : Set (ℚ × ℚ) := {r | ∃ i, inner r.1 r.2 ⊆ O i}
  have pickP : ∀ r : P, ∃ i, inner r.1.1 r.1.2 ⊆ O i := fun r => r.2
  choose c hc using pickP
  -- the points outside `W`
  have pick : ∀ p : S, ∃ i, ∃ ε > 0, half p.val (p.val + ε) ⊆ O i := fun p => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover ▸ mem_univ p)
    exact ⟨i, hO i p hi⟩
  choose i ε hε hi using pick
  have rational : ∀ p : S, ∃ q : ℚ, p.val < q ∧ (q : ℝ) < p.val + ε p := fun p =>
    exists_rat_btwn (by linarith [hε p])
  choose q hq₁ hq₂ using rational
  have inW (p : S) : inner p.val (p.val + ε p) ⊆ W := fun z hz =>
    ⟨_, _, i p, hz, fun y hy => hi p ⟨hy.1.le, hy.2⟩⟩
  have inj : InjOn q Wᶜ := by
    have key : ∀ x ∈ Wᶜ, ∀ y ∈ Wᶜ, q x = q y → ¬ x.val < y.val := by
      intro x _ y hy e h
      refine hy (inW x ⟨h, ?_⟩)
      have h₁ := hq₁ y
      have h₂ := hq₂ x
      rw [e] at h₂
      exact h₁.trans h₂
    intro x hx y hy e
    exact S.ext (le_antisymm (not_lt.mp (key y hy x hx e.symm)) (not_lt.mp (key x hx y hy e)))
  have small : (Wᶜ).Countable := countable_of_injective_of_countable_image inj (to_countable _)
  refine ⟨range c ∪ i '' Wᶜ, (countable_range c).union (small.image i), ?_⟩
  refine eq_univ_of_forall fun p => ?_
  by_cases hp : p ∈ W
  · obtain ⟨x, y, j, h, sub⟩ := hp
    obtain ⟨r, xr, rp⟩ := exists_rat_btwn h.1
    obtain ⟨s, ps, sy⟩ := exists_rat_btwn h.2
    let t : P := ⟨(r, s), j, fun z hz => sub ⟨xr.trans hz.1, hz.2.trans sy⟩⟩
    exact mem_biUnion (Or.inl ⟨t, rfl⟩) (hc t ⟨rp, ps⟩)
  · exact mem_biUnion (Or.inr ⟨p, hp, rfl⟩) (hi p ⟨le_rfl, by linarith [hε p]⟩)

/-! ### Step 3 -/

lemma no_countable_base (B : Set (Set S)) (hB : IsTopologicalBasis B) : ¬ B.Countable := by
  intro count
  have pick (x : ℝ) : ∃ O ∈ B, (⟨x⟩ : S) ∈ O ∧ O ⊆ half x (x + 1) :=
    hB.exists_subset_of_mem_open (show (⟨x⟩ : S) ∈ half x (x + 1) from ⟨le_rfl, by simp⟩)
      (half_open _ _)
  choose O hO mem sub using pick
  -- `x` is the smallest element of the set chosen for `x`
  have inj : Function.Injective fun x => (⟨O x, hO x⟩ : B) := by
    intro x y e
    have e : O x = O y := congrArg Subtype.val e
    exact le_antisymm (sub x (e ▸ mem y)).1 (sub y (e ▸ mem x)).1
  have := count.to_subtype
  exact Cardinal.not_countable_real (countable_univ_iff.mpr inj.countable)

lemma not_metrizable : ¬ MetrizableSpace S := by
  intro h
  let := metrizableSpaceMetric S
  have : SeparableSpace S := ⟨rationals, countable_range _, rationals_dense⟩
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  exact no_countable_base _ (isBasis_countableBasis S) (countable_countableBasis S)

/-! ### Step 4 -/

/-- The point of the falling diagonal over `x`. -/
def diag (x : ℝ) : S × S := (⟨x⟩, ⟨-x⟩)

/-- The square with the lower left corner `(x,y)` and the side `ε`. -/
def box (x y ε : ℝ) : Set (S × S) := half x (x + ε) ×ˢ half y (y + ε)

lemma box_open (x y ε : ℝ) : IsOpen (box x y ε) := (half_open _ _).prod (half_open _ _)

lemma corner {x y ε : ℝ} (h : 0 < ε) : ((⟨x⟩, ⟨y⟩) : S × S) ∈ box x y ε :=
  ⟨⟨le_rfl, by simpa using h⟩, ⟨le_rfl, by simpa using h⟩⟩

lemma diag_mem_box {x t : ℝ} (h : diag t ∈ box x (-x) 1) : t = x := by
  have h₁ : x ≤ t := h.1.1
  have h₂ : -x ≤ -t := h.2.1
  linarith

lemma diagonal_closed (E : Set ℝ) : IsClosed (diag '' E) := by
  refine ⟨isOpen_iff_forall_mem_open.mpr ?_⟩
  rintro ⟨⟨x⟩, ⟨y⟩⟩ hp
  rcases lt_trichotomy (-x) y with h | h | h
  · refine ⟨box x y 1, ?_, box_open _ _ _, corner one_pos⟩
    rintro _ hz ⟨t, -, rfl⟩
    have h₁ : x ≤ t := hz.1.1
    have h₂ : y ≤ -t := hz.2.1
    linarith
  · subst h
    refine ⟨box x (-x) 1, ?_, box_open _ _ _, corner one_pos⟩
    rintro _ hz ⟨t, ht, rfl⟩
    exact hp ⟨t, ht, by rw [diag_mem_box hz]; rfl⟩
  · refine ⟨box x y ((-x - y) / 2), ?_, box_open _ _ _, corner (by linarith)⟩
    rintro _ hz ⟨t, -, rfl⟩
    have h₁ : t < x + (-x - y) / 2 := hz.1.2
    have h₂ : -t < y + (-x - y) / 2 := hz.2.2
    linarith

lemma big_cover : ∃ C : Set (Set (S × S)), (∀ O ∈ C, IsOpen O) ∧ ⋃₀ C = univ ∧
    ∀ C' ⊆ C, C'.Countable → ⋃₀ C' ≠ univ := by
  let Q (x : ℝ) : Set (S × S) := box x (-x) 1
  refine ⟨insert (range diag)ᶜ (range Q), ?_, ?_, ?_⟩
  · rintro O (rfl | ⟨x, rfl⟩)
    · rw [← image_univ]; exact (diagonal_closed univ).isOpen_compl
    · exact box_open _ _ _
  · refine eq_univ_of_forall fun p => ?_
    by_cases h : p ∈ range diag
    · obtain ⟨x, rfl⟩ := h
      exact ⟨Q x, Or.inr ⟨x, rfl⟩, corner one_pos⟩
    · exact ⟨_, Or.inl rfl, h⟩
  · intro C' sub count cover
    -- none of the squares can be left out
    have needed (x : ℝ) : Q x ∈ C' := by
      obtain ⟨O, hO, h⟩ := (cover ▸ mem_univ (diag x) : diag x ∈ ⋃₀ C')
      rcases sub hO with rfl | ⟨y, rfl⟩
      · exact absurd ⟨x, rfl⟩ h
      · rwa [diag_mem_box h]
    have inj : Function.Injective fun x => (⟨Q x, needed x⟩ : C') := by
      intro x y e
      have e : Q x = Q y := congrArg Subtype.val e
      have : diag x ∈ Q y := e ▸ corner one_pos
      exact diag_mem_box this
    have := count.to_subtype
    exact Cardinal.not_countable_real (countable_univ_iff.mpr inj.countable)

/-! ### Step 5 -/

lemma square_not_normal : ¬ Normal (S × S) := by
  intro normal
  have pick (E : Set ℝ) : ∃ U : Set (S × S), IsOpen U ∧ diag '' E ⊆ U ∧
      Disjoint (closure U) (diag '' Eᶜ) := by
    have inj : Function.Injective diag := fun x y e => congrArg (fun p : S × S => p.1.val) e
    obtain ⟨U, V, oU, oV, sU, sV, d⟩ := normal _ _ (diagonal_closed E) (diagonal_closed Eᶜ)
      ((disjoint_image_iff inj).mpr disjoint_compl_right)
    exact ⟨U, oU, sU, (d.closure_left oV).mono_right sV⟩
  choose U oU sU dU using pick
  let point (r : ℚ × ℚ) : S × S := (⟨r.1⟩, ⟨r.2⟩)
  have dense : Dense (range point) := by
    have := rationals_dense.prod rationals_dense
    refine this.mono ?_
    rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨(a, b), rfl⟩
  let r (E : Set ℝ) : Set (ℚ × ℚ) := point ⁻¹' U E
  have clos (E : Set ℝ) : closure (point '' r E) = closure (U E) := by
    have e : point '' r E = U E ∩ range point := image_preimage_eq_inter_range
    rw [e]
    exact (closure_mono inter_subset_left).antisymm
      (closure_minimal (dense.open_subset_closure_inter (oU E)) isClosed_closure)
  have recover (E : Set ℝ) : E = {x | diag x ∈ closure (point '' r E)} := by
    ext x
    rw [mem_ofPred_eq, clos]
    refine ⟨fun h => subset_closure (sU E ⟨x, h, rfl⟩), fun h => ?_⟩
    by_contra k
    exact disjoint_left.mp (dU E) h ⟨x, k, rfl⟩
  have inj : Function.Injective r := fun E F e => by rw [recover E, recover F, e]
  -- the subsets of a countable set are as many as the real numbers
  obtain ⟨g⟩ : Nonempty (Set (ℚ × ℚ) ≃ ℝ) := by
    refine Cardinal.eq.mp ?_
    rw [Cardinal.mk_set, Cardinal.mk_real, Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0]
  exact Function.cantor_injective (fun E => g (r E)) (g.injective.comp inj)

/-- top.characterisations.sorgenfrey.proof. The Sorgenfrey line is a normal Hausdorff space with
clopen half-open intervals; the rational numbers are dense, open coverings have countable
subcoverings, but there is no countable base and no metric; its square is not normal and has an open
covering without a countable subcovering. -/
theorem sorgenfrey :
    ((∀ x y : ℝ, IsOpen {p : S | x ≤ p.val ∧ p.val < y} ∧
        IsClosed {p : S | x ≤ p.val ∧ p.val < y}) ∧
      Normal S ∧ T2Space S) ∧
    (Dense (range fun q : ℚ => (⟨q⟩ : S)) ∧
      (∀ (ι : Type*) (O : ι → Set S), (∀ i, IsOpen (O i)) → ⋃ i, O i = univ →
        ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, O i = univ) ∧
      (∀ B : Set (Set S), IsTopologicalBasis B → ¬ B.Countable) ∧ ¬ MetrizableSpace S) ∧
    (¬ Normal (S × S) ∧
      ∃ C : Set (Set (S × S)), (∀ O ∈ C, IsOpen O) ∧ ⋃₀ C = univ ∧
        ∀ C' ⊆ C, C'.Countable → ⋃₀ C' ≠ univ) :=
  ⟨⟨fun x y => ⟨half_open x y, half_closed x y⟩, normal, hausdorff⟩,
    ⟨rationals_dense, fun _ O hO h => countable_subcover O hO h, no_countable_base,
      not_metrizable⟩, square_not_normal, big_cover⟩

end Arche.Lessons.Recognition.Sorgenfrey
