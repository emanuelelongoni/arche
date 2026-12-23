import Mathlib

namespace Arche.Lessons.Coverings.Deck
open Set Topology FundamentalGroup PathConnectedSpace MulOpposite Subgroup Filter
noncomputable section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (c : IsCoveringMap p) {x : X}

abbrev Fib (p : E → X) (x : X) := ↥(p ⁻¹' {x})
abbrev Loops (x : X) := (FundamentalGroup X x)ᵐᵒᵖ
def go (a : Fib p x) (g : Loops x) := c.monodromy g.unop.toPath a
def move (d : deck p) (a : Fib p x) : Fib p x := ⟨d • a.val,(deck.proj_smul d _).trans a.property⟩

lemma act (a : Fib p x) (g h : Loops x) :
    go c a (g*h) = go c (go c a g) h := c.monodromy_trans_apply ..
lemma unit (a : Fib p x) : go c a 1 = a := congrFun c.monodromy_refl a

/-- top.coverings.deck.proof step 1. Compose the lifted path with the deck map. -/
theorem commute (a : Fib p x) (g : Loops x) (d : deck p) :
    go c (move d a) g = move d (go c a g) := by
  obtain ⟨⟨⟨γ⟩⟩⟩ := g
  let α := c.liftPath γ.toContinuousMap a (γ.source.trans a.property.symm)
  let β := (⟨d.val,d.val.continuous⟩ : C(E,E)).comp α
  have lifts : p ∘ β = γ := by
    change (p ∘ d.val) ∘ α = _
    rw [deck.comp_eq]
    exact c.liftPath_lifts γ.toContinuousMap a (γ.source.trans a.property.symm)
  have start : β 0 = (move d a).val := congrArg d.val (c.liftPath_zero γ.toContinuousMap a (γ.source.trans a.property.symm))
  exact Subtype.ext (c.monodromy_eq_apply_one (e := move d a) lifts start)

abbrev proj : C(E,X) := ⟨p,c.continuous⟩
def H (e : E) := (FundamentalGroup.map (proj c) e).range.op

lemma fixed (a : Fib p x) (g : Loops x) :
    go c a g = a ↔ g.unop ∈ (mapOfEq (proj c) (show p a.val = x from a.property)).range := by
  obtain ⟨e,he⟩ := a
  change p e = x at he
  subst x
  constructor
  · obtain ⟨⟨⟨γ⟩⟩⟩ := g
    intro h
    let α : Path e e := ⟨c.liftPath γ.toContinuousMap e γ.source,c.liftPath_zero ..,congrArg Subtype.val h⟩
    refine ⟨fromPath (.mk α), ?_⟩
    rw [mapOfEq_apply]
    have eq : α.map c.continuous = γ := by
      ext1
      exact c.liftPath_lifts γ.toContinuousMap e γ.source
    change fromPath (.mk (α.map c.continuous)) = fromPath (.mk γ)
    rw [eq]
  · rintro ⟨a,ha⟩
    rw [mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl] at ha
    unfold go
    rw [← ha]
    exact c.monodromy_map a.toPath

lemma localPath [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace E := by
  constructor
  intro e
  rw [hasBasis_self]
  intro U hu
  obtain ⟨f,he,_⟩ := hp.isLocalHomeomorph e
  have ht := f.map_source he
  have hh : f.symm ⁻¹' U ∈ 𝓝 (f e) := by
    change U ∈ Filter.map f.symm (𝓝 (f e))
    rwa [f.symm_map_nhds_eq he]
  obtain ⟨V,⟨hv,pc⟩,sub⟩ := (path_connected_basis _).mem_iff.mp
    (inter_mem hh (f.open_target.mem_nhds ht))
  refine ⟨f.symm '' V, ?_, pc.image' (f.continuousOn_symm.mono (sub.trans inter_subset_right)),
    image_subset_iff.mpr (sub.trans inter_subset_left)⟩
  rw [← f.symm_map_nhds_eq he]
  exact image_mem_map hv

variable [PathConnectedSpace E] [LocallyPathConnectedSpace X]
lemma lift (a b : Fib p x) (h : ∀ g, go c a g = a → go c b g = b) :
    ∃ F : C(E,E), F a = b.val ∧ p ∘ F = p := by
  obtain ⟨e,he⟩ := a
  change p e = x at he
  subst x
  have := localPath c
  apply ExistsUnique.exists
  apply c.existsUnique_continuousMap_lifts_of_range_le (f := proj c) (a₀ := e)
    (e₀ := b.val) b.property
  rintro _ ⟨γ,rfl⟩
  exact (fixed c b (op _)).mp (h _ (c.monodromy_map γ.toPath))

lemma realize (a b : Fib p x) (h : ∀ g, go c a g = a ↔ go c b g = b) :
    ∃ d : deck p, move d a = b := by
  obtain ⟨F,hF,pF⟩ := lift c a b fun g => (h g).mp
  obtain ⟨J,hJ,pJ⟩ := lift c b a fun g => (h g).mpr
  have left : J ∘ F = id := c.eq_of_comp_eq (J.continuous.comp F.continuous)
    continuous_id (by rw [← Function.comp_assoc,pJ,pF,Function.comp_id]) a
    (by simp [hF,hJ])
  have right : F ∘ J = id := c.eq_of_comp_eq (F.continuous.comp J.continuous)
    continuous_id (by rw [← Function.comp_assoc,pF,pJ,Function.comp_id]) b
    (by simp [hF,hJ])
  exact ⟨⟨⟨⟨F,J,congrFun left,congrFun right⟩,F.continuous,J.continuous⟩,pF⟩,
    Subtype.ext hF⟩

omit [LocallyPathConnectedSpace X] in
include c in
lemma unique (a : Fib p x) {d k : deck p} (h : move d a = move k a) : d = k := by
  have eq := c.eq_of_comp_eq d.val.continuous k.val.continuous
    (d.property.trans k.property.symm) a.val (congrArg Subtype.val h)
  exact Subtype.ext (Homeomorph.ext (congrFun eq))

omit [LocallyPathConnectedSpace X] in
lemma orbit (a b : Fib p x) : ∃ g, go c a g = b := by
  let α := somePath a.val b.val
  let γ : Path x x := (α.map c.continuous).cast a.property.symm b.property.symm
  exact ⟨op (fromPath (.mk γ)),Subtype.ext ((c.monodromy_eq_apply_one (γ := γ) (e := a)
    (Γ := α.toContinuousMap) rfl α.source).trans α.target)⟩

abbrev base (p : E → X) (e : E) : Fib p (p e) := ⟨e,rfl⟩
omit [PathConnectedSpace E] [LocallyPathConnectedSpace X] in
lemma stab (e : E) (g : Loops (p e)) : go c (base p e) g = base p e ↔ g ∈ H c e := by
  rw [fixed]
  change _ ↔ g.unop ∈ (FundamentalGroup.map (proj c) e).range
  simp only [MonoidHom.mem_range, mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- top.coverings.deck.proof step 2. Equality of stabilizers gives inverse lifts. -/
theorem normalizes (e : E) (g : Loops (p e)) :
    g ∈ normalizer (H c e) ↔ ∃! d : deck p, move d (base p e) = go c (base p e) g := by
  let a := base p e
  have conj (k) : g*k*g⁻¹ ∈ H c e ↔ go c (go c a g) k = go c a g := by
    rw [← stab, act, act]
    constructor
    · intro h
      simpa only [← act,mul_assoc,inv_mul_cancel,mul_one] using congrArg (go c · g) h
    · intro h
      change go c (go c (go c a g) k) g⁻¹ = a
      rw [h,← act,mul_inv_cancel,unit]
  rw [mem_normalizer_iff]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := realize c a (go c a g) fun k => (stab c e k).trans ((h k).trans (conj k))
    exact ⟨d,hd,fun _ h' => unique c a (h'.trans hd.symm)⟩
  · rintro ⟨d,hd,_⟩ k
    rw [conj,← stab]
    change go c a k = a ↔ go c (go c a g) k = go c a g
    change move d a = go c a g at hd
    rw [← hd,commute]
    exact ⟨congrArg (move d),fun h => Subtype.ext (d.val.injective (congrArg Subtype.val h))⟩

/-- top.coverings.deck.proof step 3. Evaluation realizes the normalizer quotient. -/
theorem quotient (e : E) :
    ∃ φ : (normalizer (H c e) ⧸ (H c e).subgroupOf (normalizer (H c e))) ≃* deck p,
      ∀ g : normalizer (H c e), move (φ (QuotientGroup.mk g)) (base p e) =
        go c (base p e) g.val := by
  let a := base p e
  let N := normalizer (H c e : Set (Loops (p e)))
  have ex (g : N) := ((normalizes c e g.val).mp g.property).exists
  choose D hd using ex
  let φ : N →* deck p :=
    { toFun := D
      map_one' := unique c a ((hd 1).trans (unit c a))
      map_mul' := by
        intro g k
        apply unique c a
        rw [hd]
        change go c a (g.val*k.val) = move (D g) (move (D k) (base p e))
        rw [act,hd,← commute,hd] }
  have ker : (H c e).subgroupOf N = φ.ker := by
    ext g
    change g.val ∈ H c e ↔ D g = 1
    rw [← stab,← hd]
    exact ⟨fun h => unique c a h,fun h => by rw [h]; rfl⟩
  have sur : Function.Surjective φ := by
    intro d
    obtain ⟨g,hg⟩ := orbit c a (move d a)
    have hn := (normalizes c e g).mpr ⟨d,hg.symm,fun _ h => unique c a (h.trans hg)⟩
    exact ⟨⟨g,hn⟩,unique c a ((hd ⟨g,hn⟩).trans hg)⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ sur),hd⟩

/-- top.coverings.deck.proof step 4. Every ordered pair is related precisely in the normal case. -/
theorem transitive (e : E) :
    (∀ a b : Fib p (p e), ∃ d : deck p, move d a = b) ↔ (H c e).Normal := by
  rw [← normalizer_eq_top_iff,Subgroup.eq_top_iff']
  let a := base p e
  constructor
  · intro tr g
    obtain ⟨d,h⟩ := tr a (go c a g)
    exact (normalizes c e g).mpr ⟨d,h,fun _ h' => unique c a (h'.trans h.symm)⟩
  · intro all b z
    have reach (y : Fib p (p e)) : ∃ d : deck p, move d a = y := by
      obtain ⟨g,rfl⟩ := orbit c a y
      exact ((normalizes c e g).mp (all g)).exists
    obtain ⟨d,rfl⟩ := reach b
    obtain ⟨k,rfl⟩ := reach z
    refine ⟨k*d⁻¹,Subtype.ext ?_⟩
    change (k*d⁻¹) • (d • e) = k • e
    simp [mul_smul]
end
end Arche.Lessons.Coverings.Deck
