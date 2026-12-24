import Arche.Lessons.SurfaceWords.SidePaths

/-! The group of a connected finite graph (top.surfaces.classification.proof, Steps 1 and 2).

We use the opposite of Mathlib's fundamental group, in which `ab` is the loop `a` followed by the loop `b`.
* `free_edges`: with one vertex the group is free on the edges.
* `chain`: the chain of a path, which counts how often it passes each edge. `chain_closed`, `chain_onto` and
  `chain_ker` say that the chains of loops are the closed chains, and that the loops with the chain 0 are the
  products of commutators. So the commutator quotient is the group of closed chains.
* `closed_rank`: its rank is `E - V + 1`. -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.Points
open Arche.Lessons.SurfaceWords.SideGraph Arche.Lessons.SurfaceWords.SidePaths
namespace Arche.Lessons.SurfaceWords.GraphGroup
noncomputable section

section General
variable {X G H : Type*} [TopologicalSpace X] [Group G] [Group H]

/-- The homomorphism of the group of loops that a rule for paths gives. -/
def homOp (Ψ : Val X G) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun a := Quotient.lift (s := Path.Homotopic.setoid x x) Ψ.val (fun _ _ => Ψ.homotopic) a.unop.toPath
  map_one' := Ψ.refl x
  map_mul' a b := by
    obtain ⟨p, hp⟩ := cls_surj a.unop
    obtain ⟨q, hq⟩ := cls_surj b.unop
    rw [unop_mul, ← hp, ← hq]
    exact Ψ.trans p q

lemma homOp_cls (Ψ : Val X G) {x : X} (p : Path x x) : homOp Ψ x (op (cls p)) = Ψ.val p := rfl

/-- The rule for paths `c_y γ c_z⁻¹`. -/
def loops {x : X} (c : ∀ y, Path x y) : Val X (FundamentalGroup X x)ᵐᵒᵖ := valOf c (MonoidHom.id _)

lemma loops_val {x : X} (c : ∀ y, Path x y) {y z : X} (p : Path y z) :
    (loops c).val p = op (cls (close c p)) := rfl

lemma loops_loop {x : X} (c : ∀ y, Path x y) (hc : c x = Path.refl x) (p : Path x x) :
    (loops c).val p = op (cls p) := valOf_loop c hc _ p

/-- Apply a homomorphism to the values. -/
def mapVal (f : G →* H) (Φ : Val X G) : Val X H where
  val p := f (Φ.val p)
  homotopic h := congrArg f (Φ.homotopic h)
  trans p q := by rw [Φ.trans, map_mul]

end General

variable {L Y : Type*} [TopologicalSpace Y] [TopologicalSpace L] [DiscreteTopology L]
  {κ : L × I → Y} (h : Edges κ) {v : Y}

/-- If the graph has one vertex, its group is free on the edges. -/
theorem free_edges [PathConnectedSpace Y] (hv : verts κ = {v}) (h0 : ∀ a, κ (a, 0) = v)
    (h1 : ∀ a, κ (a, 1) = v) :
    ∃ e : (FundamentalGroup Y v)ᵐᵒᵖ ≃* FreeGroup L,
      ∀ a, e (op (cls ((edge h.quot.continuous a).cast (h0 a).symm (h1 a).symm))) = FreeGroup.of a := by
  have mv : v ∈ verts κ := hv ▸ rfl
  obtain ⟨Φ, hΦ⟩ := exists_val h (FreeGroup.of : L → FreeGroup L)
  obtain ⟨c, hc⟩ := exists_ways v
  let l (a : L) : Path v v := (edge h.quot.continuous a).cast (h0 a).symm (h1 a).symm
  let f : FreeGroup L →* (FundamentalGroup Y v)ᵐᵒᵖ := FreeGroup.lift fun a => op (cls (l a))
  have hl (a) : homOp Φ v (op (cls (l a))) = FreeGroup.of a := by
    rw [homOp_cls, ← hΦ a]; exact Φ.congr fun t => rfl
  have fe (a) : (loops c).val (edge h.quot.continuous a) = op (cls (l a)) := by
    rw [← loops_loop c hc]; exact Val.congr _ fun t => rfl
  refine ⟨MonoidHom.toMulEquiv (homOp Φ v) f ?_ ?_, hl⟩
  · refine MonoidHom.ext fun a => ?_
    obtain ⟨p, hp⟩ := cls_surj a.unop
    obtain rfl : a = op (cls p) := by rw [hp]; rfl
    have := val_unique h (Φ := mapVal f Φ) (Ψ := loops c) (fun a => by
      change f (Φ.val _) = _
      rw [hΦ, FreeGroup.lift_apply_of, fe]) mv mv p
    rw [loops_loop c hc] at this
    exact this
  · refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hl]; rfl

/-! ### Chains -/

open Classical in
/-- The chain of a path. -/
def chain : Val Y (Multiplicative (L → ℤ)) :=
  (exists_val h fun a => Multiplicative.ofAdd (Pi.single a 1 : L → ℤ)).choose

open Classical in
lemma chain_edge (a : L) : (chain h).val (edge h.quot.continuous a) = Multiplicative.ofAdd (Pi.single a 1) :=
  (exists_val h fun a => Multiplicative.ofAdd (Pi.single a 1 : L → ℤ)).choose_spec a

/-- The chain of a loop. -/
def loopChain (v : Y) : (FundamentalGroup Y v)ᵐᵒᵖ →* Multiplicative (L → ℤ) := homOp (chain h) v

open Classical in
/-- The chain of a point. -/
def pt0 (κ : L × I → Y) (y : Y) : verts κ → ℤ := fun p => if (p : Y) = y then 1 else 0

variable [Fintype L]

/-- The border of a chain. -/
def border (κ : L × I → Y) : (L → ℤ) →ₗ[ℤ] (verts κ → ℤ) :=
  ∑ a, (LinearMap.proj a : (L → ℤ) →ₗ[ℤ] ℤ).smulRight (pt0 κ (κ (a, 1)) - pt0 κ (κ (a, 0)))

omit [TopologicalSpace Y] [TopologicalSpace L] [DiscreteTopology L] in
lemma border_apply (z : L → ℤ) :
    border κ z = ∑ a, z a • (pt0 κ (κ (a, 1)) - pt0 κ (κ (a, 0))) := by
  simp [border]

/-- The border of the chain of a path is its end minus its start. -/
lemma border_chain {y z : Y} (hy : y ∈ verts κ) (hz : z ∈ verts κ) (p : Path y z) :
    border κ (Multiplicative.toAdd ((chain h).val p)) = pt0 κ z - pt0 κ y := by
  classical
  let Φ : Val Y (Multiplicative (verts κ → ℤ)) := mapVal (border κ).toAddMonoidHom.toMultiplicative (chain h)
  let Ψ : Val Y (Multiplicative (verts κ → ℤ)) := cob fun y => Multiplicative.ofAdd (pt0 κ y)
  have := val_unique h (Φ := Φ) (Ψ := Ψ) (fun a => by
    change Multiplicative.ofAdd (border κ (Multiplicative.toAdd ((chain h).val (edge _ a)))) =
      Multiplicative.ofAdd (-pt0 κ (κ (a, 0)) + pt0 κ (κ (a, 1)))
    rw [chain_edge, toAdd_ofAdd, border_apply, Finset.sum_eq_single a]
    · simp [sub_eq_neg_add]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp) hy hz p
  refine (congrArg Multiplicative.toAdd this).trans ?_
  change -pt0 κ y + pt0 κ z = _
  abel

lemma chain_closed (hv : v ∈ verts κ) (a : (FundamentalGroup Y v)ᵐᵒᵖ) :
    border κ (Multiplicative.toAdd (loopChain h v a)) = 0 := by
  obtain ⟨p, hp⟩ := cls_surj a.unop
  obtain rfl : a = op (cls p) := by rw [hp]; rfl
  exact (border_chain h hv hv p).trans (sub_self _)

omit [TopologicalSpace Y] [TopologicalSpace L] [DiscreteTopology L] [Fintype L] in
lemma sum_pt0 [Fintype (verts κ)] {T : Type*} [AddCommGroup T] (C : Y → T) {y : Y} (hy : y ∈ verts κ) :
    ∑ p : verts κ, pt0 κ y p • C p = C y := by
  classical
  rw [Finset.sum_eq_single ⟨y, hy⟩]
  · simp [pt0]
  · intro p _ hp
    have : (p : Y) ≠ y := fun e => hp (Subtype.ext e)
    simp [pt0, this]
  · simp

omit [DiscreteTopology L] [TopologicalSpace L] [TopologicalSpace Y] [Fintype L] in
lemma end_mem (a : L) (b : Bool) : κ (a, tip b) ∈ verts κ := ⟨(a, b), rfl⟩

omit [Fintype L] in
open Classical in
lemma chain_loop [PathConnectedSpace Y] (c : ∀ y, Path v y) (a : L) :
    Multiplicative.toAdd (loopChain h v ((loops c).val (edge h.quot.continuous a))) =
      Pi.single a 1 - (Multiplicative.toAdd ((chain h).val (c (κ (a, 1)))) -
        Multiplicative.toAdd ((chain h).val (c (κ (a, 0))))) := by
  change Multiplicative.toAdd ((chain h).val (close c _)) = _
  unfold close
  rw [Val.trans, Val.trans, Val.symm, chain_edge]
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  abel

/-- The closed chains are the chains of loops: the loops that pass one edge, and otherwise the chosen paths. -/
lemma chain_onto [PathConnectedSpace Y] [Fintype (verts κ)] (z : L → ℤ) (hz : border κ z = 0) :
    ∃ a, loopChain h v a = Multiplicative.ofAdd z := by
  classical
  obtain ⟨c, -⟩ := exists_ways v
  let C (y : Y) : L → ℤ := Multiplicative.toAdd ((chain h).val (c y))
  let l (a : L) : (FundamentalGroup Y v)ᵐᵒᵖ := (loops c).val (edge h.quot.continuous a)
  refine ⟨(Finset.univ.toList.map fun a => l a ^ z a).prod, Multiplicative.toAdd.injective ?_⟩
  -- the sum of the chains of the chosen paths depends only on the border
  have key : ∑ a, z a • (C (κ (a, 1)) - C (κ (a, 0))) = 0 := by
    have split (a : L) : C (κ (a, 1)) - C (κ (a, 0)) = ∑ p : verts κ, (pt0 κ (κ (a, 1)) - pt0 κ (κ (a, 0))) p • C p := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact (congrArg₂ (· - ·) (sum_pt0 C (end_mem a true)) (sum_pt0 C (end_mem a false))).symm
    simp only [split, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have e := congrFun hz p
    rw [border_apply, Finset.sum_apply] at e
    simp only [smul_smul, ← Finset.sum_smul]
    rw [show ∑ a, z a * (pt0 κ (κ (a, 1)) - pt0 κ (κ (a, 0))) p = 0 from e, zero_smul]
  rw [map_list_prod, List.map_map, toAdd_ofAdd]
  have (l' : List L) : Multiplicative.toAdd ((l'.map (loopChain h v ∘ fun a => l a ^ z a)).prod) =
      (l'.map fun a => z a • (Pi.single a 1 - (C (κ (a, 1)) - C (κ (a, 0))) : L → ℤ)).sum := by
    induction l' with
    | nil => rfl
    | cons a l' ih =>
      rw [List.map_cons, List.prod_cons, toAdd_mul, ih, List.map_cons, List.sum_cons, Function.comp_apply,
        map_zpow, toAdd_zpow, chain_loop h c a]
  rw [this, Finset.sum_map_toList]
  simp only [smul_sub, Finset.sum_sub_distrib] at key ⊢
  rw [key, sub_zero]
  funext b
  simp [Finset.sum_apply, Pi.single_apply]

/-- A loop with the chain 0 is a product of commutators. -/
lemma chain_ker [PathConnectedSpace Y] (hv : v ∈ verts κ) (a : (FundamentalGroup Y v)ᵐᵒᵖ)
    (ha : loopChain h v a = 1) : Group.Abelianization.of a = 1 := by
  classical
  obtain ⟨c, hc⟩ := exists_ways v
  let of : (FundamentalGroup Y v)ᵐᵒᵖ →* Group.Abelianization (FundamentalGroup Y v)ᵐᵒᵖ := Group.Abelianization.of
  -- an edge goes to the class of its loop
  let g : Multiplicative (L → ℤ) →* Group.Abelianization (FundamentalGroup Y v)ᵐᵒᵖ :=
    { toFun := fun z => ∏ a, of ((loops c).val (edge h.quot.continuous a)) ^ (Multiplicative.toAdd z a)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }
  obtain ⟨p, hp⟩ := cls_surj a.unop
  obtain rfl : a = op (cls p) := by rw [hp]; rfl
  have := val_unique h (Φ := mapVal g (chain h)) (Ψ := mapVal of (loops c)) (fun a => by
    change g ((chain h).val _) = of _
    rw [chain_edge]
    change ∏ b, _ ^ (Pi.single a 1 : L → ℤ) b = _
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp) hv hv p
  change g ((chain h).val p) = of ((loops c).val p) at this
  rw [loops_loop c hc, show (chain h).val p = 1 from ha, map_one] at this
  exact this.symm

include h in
/-- The rank of the group of closed chains is `E - V + 1`. -/
lemma closed_rank [PathConnectedSpace Y] [Fintype (verts κ)] (hv : v ∈ verts κ) :
    Module.finrank ℤ (LinearMap.ker (border κ)) + Fintype.card (verts κ) = Fintype.card L + 1 := by
  classical
  -- the borders are the chains of points with the sum 0
  let s : (verts κ → ℤ) →ₗ[ℤ] ℤ := ∑ p, LinearMap.proj p
  have hs (f) : s f = ∑ p, f p := by simp [s]
  have one {y : Y} (hy : y ∈ verts κ) : s (pt0 κ y) = 1 := by
    rw [hs]; simpa using sum_pt0 (κ := κ) (fun _ => (1 : ℤ)) hy
  have range : LinearMap.range (border κ) = LinearMap.ker s := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, border_apply, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, map_sub, show s (pt0 κ (κ (a, 1))) = 1 from one (end_mem a true),
        show s (pt0 κ (κ (a, 0))) = 1 from one (end_mem a false), sub_self, smul_zero]
    · intro f hf
      rw [LinearMap.mem_ker, hs] at hf
      have : f = ∑ p, f p • (pt0 κ (p : Y) - pt0 κ v) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hf, zero_smul, sub_zero]
        funext q
        rw [Finset.sum_apply, Finset.sum_eq_single q]
        · simp [pt0]
        · intro p _ hp
          have : (q : Y) ≠ p := fun e => hp (Subtype.ext e).symm
          simp [pt0, this]
        · simp
      rw [this]
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      exact ⟨_, border_chain h hv p.2 (PathConnectedSpace.somePath v (p : Y))⟩
  have r1 := LinearMap.finrank_range_add_finrank_ker (border κ)
  have r2 := LinearMap.finrank_range_add_finrank_ker s
  have : LinearMap.range s = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro n
    exact ⟨n • pt0 κ v, by rw [map_smul, one hv]; simp⟩
  rw [this, finrank_top, Module.finrank_self, ← range] at r2
  rw [Module.finrank_pi] at r1 r2
  omega

end
end Arche.Lessons.SurfaceWords.GraphGroup
