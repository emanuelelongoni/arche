import Arche.Lessons.Next.N4Sheets.FalseUniversal
import Arche.Lessons.Next.N4Sheets.SharedC
import Arche.Lessons.Next.N4Turns.HomotopyInvariance

/-!
`x.top.sheets.cone`: the tent over the shrinking rings. It can be pulled up to the tip, but a
neighbourhood that does not reach the tip projects back to the rings.
-/

namespace Arche.Lessons.Next.N4Sheets.Cone
open Set _root_.Topology unitInterval
open Arche.Lessons.Coverings Arche.Lessons.Next.N4Turns
open Arche.Lessons.First.W4Topology.Retracts
open FalseUniversal (H o C contains around around_ne ring_C)

noncomputable section

universe u

/-- All points `(x, 1)` are identified. -/
def tent : Setoid (H × I) where
  r a b := a = b ∨ (a.2 = 1 ∧ b.2 = 1)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h h' => by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- The space `Z`. -/
abbrev Z := Quotient tent
abbrev mk (x : H) (u : I) : Z := Quotient.mk tent (x, u)
/-- The tip. -/
def tip : Z := mk o 1

lemma mk_tip (x : H) : mk x 1 = tip := Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-! ### `H` is compact and `Z` is a Hausdorff space -/

lemma H_closed : IsClosed H := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_cases h0 : z = 0
  · exact h0 ▸ o.2
  have hz : z ∈ closure (H \ {0}) := by
    have : z ∈ closure ((H \ {0}) ∪ {0}) := closure_mono (by simp) hz
    rw [closure_union, closure_singleton] at this
    exact this.resolve_right h0
  have c : ContinuousAt FalseUniversal.num z :=
    ContinuousAt.div (continuous_const.mul Complex.continuous_re).continuousAt
      Complex.continuous_normSq.continuousAt (Complex.normSq_pos.mpr h0).ne'
  have cl : IsClosed ((fun n : ℕ => (n : ℝ)) '' {n | 1 ≤ n}) :=
    Nat.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have := c.continuousWithinAt.mem_closure hz (t := (fun n : ℕ => (n : ℝ)) '' {n | 1 ≤ n}) (by
    rintro y ⟨⟨m, hm, h⟩, hy⟩
    exact ⟨m, hm, (FalseUniversal.num_eq hm h hy).symm⟩)
  rw [cl.closure_eq] at this
  obtain ⟨m, hm, e⟩ := this
  refine ⟨m, hm, (FalseUniversal.mem_C hm).mpr ?_⟩
  have pos := Complex.normSq_pos.mpr h0
  have e := (eq_div_iff pos.ne').mp e
  have : ‖1 - m * z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply] at e ⊢
    simp
    linear_combination (m : ℝ) * e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

lemma H_bound {z : ℂ} (hz : z ∈ H) : ‖z‖ ≤ 2 := by
  obtain ⟨m, hm, h⟩ := hz
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [FalseUniversal.mem_C hm] at h
  have := norm_sub_le (1 : ℂ) (1 - m * z)
  rw [sub_sub_cancel, h, norm_one, norm_mul, Complex.norm_natCast] at this
  nlinarith [norm_nonneg z]

instance : CompactSpace H := isCompact_iff_compactSpace.mp
  (Metric.isCompact_of_isClosed_isBounded H_closed
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2) |>.subset fun z hz => by
      simpa using H_bound hz))

/-- The tent in space, `(x, u) ↦ ((1 - u)x, u)`. -/
def inSpace : Z → ℂ × ℝ := Quotient.lift (fun a => ((1 - a.2.1 : ℝ) * a.1.1, a.2.1)) (by
  rintro ⟨x, u⟩ ⟨y, v⟩ (h | ⟨h, h'⟩)
  · rw [h]
  · dsimp only at h h'
    simp [h, h'])

instance : T2Space Z := by
  refine T2Space.of_injective_continuous (f := inSpace) ?_
    (Continuous.quotient_lift (by fun_prop) _)
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  obtain rfl : u = v := Subtype.ext h2
  by_cases hu : u = 1
  · exact Quotient.sound (Or.inr ⟨hu, hu⟩)
  · have : ((1 - u.1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, sub_ne_zero]
      exact fun h => hu (Subtype.ext h.symm)
    exact congrArg (fun x => mk x u) (Subtype.ext (mul_left_cancel₀ this h1))

/-! ### Step 1 -/

/-- `u + t(1 - u)`. -/
def rise (u t : I) : I := ⟨u + t * (1 - u), by
  have := u.2; have := t.2
  constructor
  · nlinarith [u.2.1, u.2.2, t.2.1]
  · nlinarith [u.2.1, u.2.2, t.2.1, t.2.2]⟩

lemma rise_cont : Continuous fun a : I × I => rise a.1 a.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The maps `h_t(x, u) = (x, u + t(1 - u))`. -/
def pull (a : Z × I) : Z := Quotient.map (fun b : H × I => (b.1, rise b.2 a.2)) (by
  rintro b c (rfl | ⟨h, h'⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩ <;> simp [rise, h, h']) a.1

lemma pull_mk (x : H) (u t : I) : pull (mk x u, t) = mk x (rise u t) := rfl

/-- `Z × [0,1]` has the quotient topology, since a compact space goes onto a Hausdorff space. -/
lemma pull_cont : Continuous pull := by
  let f : (H × I) × I → Z × I := Prod.map (Quotient.mk tent) id
  have cf : Continuous f := continuous_quotient_mk'.prodMap continuous_id
  have hf : IsQuotientMap f := cf.isClosedMap.isQuotientMap cf
    (Quotient.mk_surjective.prodMap Function.surjective_id)
  rw [hf.continuous_iff]
  exact continuous_quotient_mk'.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (rise_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The set that consists of the tip is a deformation retract. -/
lemma retract : IsDeformationRetract ({tip} : Set Z) := by
  refine ⟨pull, pull_cont, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩
    refine congrArg (mk x) (Subtype.ext ?_)
    simp [rise]
  · rintro ⟨x, u⟩
    refine (congrArg (mk x) (Subtype.ext ?_)).trans (mk_tip x)
    simp [rise]
  · rintro _ rfl t
    refine (congrArg (mk o) (Subtype.ext ?_)).trans (mk_tip o)
    simp [rise]

/-- `Z` is simply connected, by `top.turns.homotopy-invariance`. -/
instance simple : SimplyConnectedSpace Z := by
  have pt : HomotopyInvariance.Simply ({tip} : Set Z) := by
    have : Subsingleton ({tip} : Set Z) := inferInstance
    refine ⟨fun x y => Subsingleton.elim x y ▸ .refl _, fun b => ⟨?_⟩⟩
    rintro ⟨⟨α⟩⟩ ⟨⟨β⟩⟩
    have : α = β := by ext t; exact congrArg _ (Subsingleton.elim _ _)
    rw [this]
  obtain ⟨j, s⟩ := HomotopyInvariance.homotopyInvariance.{0, 0}.2.2.2 _ _
    ⟨_, deformation.1 Z _ retract⟩ pt
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨⟨tip⟩, j⟩, fun {x} γ => ?_⟩
  have := s x
  exact Path.Homotopic.Quotient.eq.mp
    (congrArg FundamentalGroup.toPath (Subsingleton.elim (HomotopyInvariance.cls γ)
      (HomotopyInvariance.cls (.refl x))))

/-! ### Step 2 -/

/-- The point `(0, 0)` of `Z`. -/
def foot : Z := mk o 0

/-- The points `(x, u)` with `u < 1/2`. -/
def low : Set Z := {z | (inSpace z).2 < 1 / 2}

lemma low_open : IsOpen low := by
  have : Continuous inSpace := Continuous.quotient_lift (by fun_prop) _
  exact isOpen_lt (continuous_snd.comp this) continuous_const

/-- The map `π : N → H`, `π(x, u) = x`. -/
def down (z : low) : H := (Quotient.out z.1).1

lemma down_mk (x : H) (u : I) (h : mk x u ∈ low) : down ⟨mk x u, h⟩ = x := by
  have h : u.1 < 1 / 2 := h
  rcases Quotient.exact (Quotient.out_eq (mk x u)) with e | ⟨-, e⟩
  · exact congrArg Prod.fst e
  · dsimp only at e
    rw [e] at h
    norm_num at h

lemma down_cont : Continuous down := by
  have hq : IsQuotientMap (Quotient.mk tent) := isQuotientMap_quotient_mk'
  rw [(hq.restrictPreimage_isOpen low_open).continuous_iff]
  refine (continuous_fst.comp continuous_subtypeVal).congr ?_
  rintro ⟨⟨x, u⟩, h⟩
  exact (down_mk x u h).symm

/-- No neighbourhood of the foot inside `N` is simply connected. -/
theorem not_simple {M : Set Z} (hM : M ∈ 𝓝 foot) (sub : M ⊆ low) : ¬ SimplyConnectedSpace M := by
  intro s
  have c : Continuous fun x : H => mk x 0 :=
    continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  obtain ⟨m, hm, hU⟩ := contains (c.continuousAt.preimage_mem_nhds hM : _ ∈ 𝓝 o)
  have inM (t) : mk (around hm t) 0 ∈ M := hU _ (ring_C hm _)
  have hf : foot ∈ M := by
    have := inM 0
    rwa [(around hm).source] at this
  let α : Path (⟨foot, hf⟩ : M) ⟨foot, hf⟩ :=
    ⟨⟨fun t => ⟨mk (around hm t) 0, inM t⟩, (c.comp (around hm).continuous).subtype_mk _⟩,
      Subtype.ext (by simp [foot]), Subtype.ext (by simp [foot])⟩
  have h := (SimplyConnectedSpace.paths_homotopic α (.refl _)).map
    ⟨fun x : M => down ⟨x.1, sub x.2⟩, down_cont.comp (continuous_subtypeVal.subtype_mk _)⟩
  have aux {z : H} (β : Path z z) (hz : z = o) (l : ∀ t, β t = around hm t)
      (c : β.Homotopic (.refl z)) : False := by
    subst hz
    exact around_ne hm (by rwa [show β = around hm from by ext t; rw [l t]] at c)
  exact aux _ (down_mk o 0 _) (fun t => down_mk _ 0 _) h

/-! ### Step 3 -/

/-- Each fibre has one point, and a covering with one sheet is a homeomorphism. -/
theorem only {E : Type u} [TopologicalSpace E] [PathConnectedSpace E] {p : E → Z}
    (hp : IsCoveringMap p) : SharedC.Iso p (id : Z → Z) := by
  have inj : Function.Injective p := by
    intro a b h
    have card := (FibreAction.cosets hp a).2
    have : Subsingleton (FundamentalGroup Z (p a)) := inferInstance
    rw [Subsingleton.elim (MonoidHom.range _) ⊤, Subgroup.index_top, Nat.card_eq_one_iff_unique] at card
    have := card.1
    exact congrArg Subtype.val (Subsingleton.elim (⟨a, rfl⟩ : p ⁻¹' {p a}) ⟨b, h.symm⟩)
  have sur : Function.Surjective p := fun z => by
    obtain ⟨e⟩ := (inferInstance : Nonempty E)
    let d := hp.monodromy (.mk (PathConnectedSpace.somePath (p e) z)) ⟨e, rfl⟩
    exact ⟨d.1, d.2⟩
  exact ⟨hp.isLocalHomeomorph.toHomeomorphOfBijective ⟨inj, sur⟩, rfl⟩

/-- Certifies `x.top.sheets.cone.solution`, parts (a), (b) and (c). -/
theorem cone :
    -- (a)
    SimplyConnectedSpace Z ∧ Universal.Semi Z ∧
    -- (b)
    (∃ N ∈ 𝓝 foot, ∀ M ∈ 𝓝 foot, M ⊆ N → ¬ SimplyConnectedSpace M) ∧
    -- (c) one covering, the identity
    (PathConnectedSpace Z ∧ IsCoveringMap (id : Z → Z)) ∧
    ∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → Z), IsCoveringMap p →
      SharedC.Iso p (id : Z → Z) := by
  refine ⟨simple, fun _ => ⟨univ, Filter.univ_mem, fun γ _ => SimplyConnectedSpace.paths_homotopic _ _⟩,
    ⟨low, low_open.mem_nhds ?_, fun M hM => not_simple hM⟩,
    ⟨inferInstance, isLocalHomeomorph_iff_isCoveringMap.mp (Homeomorph.refl Z).isLocalHomeomorph⟩, fun E _ _ p hp => only hp⟩
  change (0 : ℝ) < 1 / 2
  norm_num

end

end Arche.Lessons.Next.N4Sheets.Cone
