import Arche.Lessons.Next.N4Sheets.SharedGraph
import Arche.Lessons.Coverings.Sheets
import Arche.Lessons.Next.N4Turns.SharedGroups

/-!
`x.top.sheets.laid-out`: a covering is its own closure exactly if it is normal, the hexagon with doubled
sides, and coverings of the figure eight with `n` sheets whose closure has `n!` sheets.
-/

namespace Arche.Lessons.Next.N4Sheets.LaidOut
open Set _root_.Topology MulOpposite
open Arche.Lessons.Coverings
open Closure (qh Eh l₁ Hq IsNormal)
open FigureEightSpace (X point)
open SharedGraph
open Arche.Lessons.SurfaceWords.PathValues
open scoped Nat

noncomputable section
universe u v

/-! ### Step 1 -/

section Normal
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace E]

omit [PathConnectedSpace X] [PathConnectedSpace E] in
/-- The kernel `K` of the action on the fibre lies in the stabiliser `H` of a point. -/
lemma ker_le (c : IsCoveringMap p) (e₁ : E) [Finite ↥(p ⁻¹' {p e₁})] :
    Hq c e₁ ≤ Deck.H c e₁ := fun g hg => by
  rw [← Deck.stab]
  exact DFunLike.congr_fun ((Closure.mem_H c e₁ g).mp hg) (Deck.base p e₁)

omit [PathConnectedSpace X] in
/-- `H = K` exactly if `H` is normal: then `H` is the stabiliser of every point. -/
lemma eq_iff (c : IsCoveringMap p) (e₁ : E) [Finite ↥(p ⁻¹' {p e₁})] :
    Deck.H c e₁ = Hq c e₁ ↔ (Deck.H c e₁).Normal := by
  refine ⟨fun h => h ▸ Closure.H_normal c e₁, fun nor => le_antisymm (fun g hg => ?_) (ker_le c e₁)⟩
  rw [Closure.mem_H]
  refine Equiv.ext fun j => ?_
  change Deck.go c j g = j
  obtain ⟨k, rfl⟩ := Deck.orbit c (Deck.base p e₁) j
  have := (Deck.stab c e₁ _).mpr (nor.conj_mem g hg k)
  rw [← Deck.act]
  conv_rhs => rw [← this, ← Deck.act]
  simp

/-- `n` is the index of `H` and `|P|` is the index of `K`. -/
theorem partA (c : IsCoveringMap p) {n : ℕ} (hn : 1 ≤ n) (count : ∀ y, Nat.card ↥(p ⁻¹' {y}) = n)
    (e₁ : E) :
    ((∀ y, Nat.card ↥(qh (p := p) e₁ ⁻¹' {y}) = n) ↔ IsNormal c) ∧ (n = 2 → IsNormal c) := by
  have fin : Finite ↥(p ⁻¹' {p e₁}) := Nat.finite_of_card_ne_zero (by rw [count]; omega)
  have iH : (Deck.H c e₁).index = n :=
    (SharedC.index_op _).trans ((FibreAction.cosets c e₁).2.symm.trans (count _))
  have iK : (Hq c e₁).index = Nat.card (Closure.P c (p e₁)) := by
    rw [← Closure.θ_ker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (Closure.θ_surj c e₁)]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have key : Nat.card (Closure.P c (p e₁)) = n ↔ IsNormal c := by
    constructor
    · intro h
      refine Closure.normal_all c ((eq_iff c e₁).mp (le_antisymm ?_ (ker_le c e₁)))
      have := Subgroup.relIndex_mul_index (ker_le c e₁)
      rw [iH, iK, h] at this
      exact Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right hn (by rw [this, one_mul]))
    · intro h
      rw [← iK, ← (eq_iff c e₁).mpr (h e₁), iH]
  have ovr := Closure.card_over c e₁
  refine ⟨⟨fun h => key.mp (ovr.symm.trans (h _)), fun h y => ?_⟩, ?_⟩
  · obtain ⟨F⟩ := Sheets.sheets (Closure.cq c e₁) y (p e₁)
    exact (Nat.card_congr F).trans (ovr.trans (key.mpr h))
  · rintro rfl
    refine key.mp (Nat.dvd_antisymm ?_ ?_)
    · have := Subgroup.card_subgroup_dvd_card (Closure.P c (p e₁))
      rwa [Nat.card_perm, count] at this
    · have := Closure.dvd_card c e₁
      rwa [count] at this

end Normal

/-! ### The orderings as a graph -/

section Orderings
variable {V : Type} [TopologicalSpace V] [DiscreteTopology V] (α : Bool → Equiv.Perm V)

instance : TopologicalSpace (Equiv.Perm V) := ⊥
instance : DiscreteTopology (Equiv.Perm V) := ⟨rfl⟩

/-- An ordering is a permutation `w`, with the entry `w j` at the place `j`. The letter `b` exchanges
the entries by `α b`. -/
def lists (b : Bool) : Equiv.Perm (Equiv.Perm V) := Equiv.mulLeft (α b)

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma act_lists (g : FundamentalGroup X point) (w : Equiv.Perm V) :
    act (lists α) g w = act α g * w := by
  have : act (lists α) = (MulAction.toPermHom (Equiv.Perm V) (Equiv.Perm V)).comp (act α) :=
    loops_ext fun b => by
      rw [act_lp, MonoidHom.comp_apply, act_lp]; rfl
  rw [this]; rfl

/-- The closure is the graph of the orderings: in both a loop is closed exactly if it moves no sheet. -/
theorem orderings [Finite V] [PathConnectedSpace (G α)] [PathConnectedSpace (G (lists α))]
    (e₁ : G α) (h₁ : pr α e₁ = point) : SharedC.Iso (qh (p := pr α) e₁) (pr (lists α)) := by
  obtain ⟨v₀, hv⟩ := (fibre α).surjective ⟨e₁, h₁⟩
  obtain rfl : vtx α v₀ = e₁ := congrArg Subtype.val hv
  have : Finite ↥(pr α ⁻¹' {pr α (vtx α v₀)}) := Finite.of_equiv V (fibre α)
  let a : Classification.Fiber (qh (p := pr α) (vtx α v₀)) point := ⟨l₁ _, rfl⟩
  refine (Classification.classify (Closure.cq (covering α) (vtx α v₀)) (covering (lists α)) a
    (fibre _ 1)).mpr ⟨1, fun k => ?_⟩
  rw [inv_one, one_mul, mul_one, Classification.fixed, Classification.fixed, monodromy,
    (fibre _).apply_eq_iff_eq, act_lists, mul_one]
  have m := (Deck.stab (Closure.cq (covering α) (vtx α v₀)) (l₁ _) (op k)).trans
    (Closure.mem_H (covering α) (vtx α v₀) (op k))
  refine Iff.trans m ?_
  constructor
  · intro h
    refine Equiv.ext fun v => (fibre α).injective ?_
    rw [← monodromy]
    exact DFunLike.congr_fun h (fibre α v)
  · intro h
    refine Equiv.ext fun x => ?_
    obtain ⟨v, rfl⟩ := (fibre α).surjective x
    exact (monodromy α k v).trans (by rw [h]; rfl)

end Orderings

/-! ### Step 2 -/

/-- `a` exchanges the first two sheets, `b` the last two. The sheets are `0, 1, 2`. -/
def three (b : Bool) : Equiv.Perm (Fin 3) := cond b (Equiv.swap 1 2) (Equiv.swap 0 1)

/-- `a` for even `k` and `b` for odd `k`. -/
def letter (k : ℕ) : Bool := k % 2 == 1

/-- Go on with `a` and `b` in turn. -/
def ring : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | k + 1 => lists three (letter k) (ring k)

lemma ring_facts : (∀ x, ∃ k : Fin 6, ring k = x) ∧ (∀ k l : Fin 6, ring k = ring l → k = l) ∧
    ring 6 = ring 0 ∧ ∀ k : Fin 6, lists three (letter k) (ring k) = ring (k + 1) ∧
      lists three (letter k) (ring (k + 1)) = ring k := by decide

/-- The place on the ring. -/
def idx (x : Equiv.Perm (Fin 3)) : ℕ :=
  if x = ring 1 then 1 else if x = ring 2 then 2 else if x = ring 3 then 3 else
    if x = ring 4 then 4 else if x = ring 5 then 5 else 0

lemma ring_idx : ∀ x, ring (idx x) = x := by decide
lemma idx_ring : ∀ k : Fin 6, idx (ring k) = k := by decide
lemma idx_lt : ∀ x, idx x < 6 := by decide

/-- The tree consists of the first five edges on the ring. The seven others are outside. -/
def Out (a : Equiv.Perm (Fin 3) × Bool) : Prop := ¬ ∃ k : Fin 5, a = (ring k, letter k)
instance : DecidablePred Out := fun _ => inferInstanceAs (Decidable (¬ _))

lemma seven : Fintype.card {a // Out a} = 7 ∧
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧ Fintype.card (Equiv.Perm (Fin 3) × Bool) = 12 := by
  decide

/-- The way along the ring. -/
def ways : ∀ k, Path (vtx (lists three) (ring 0)) (vtx (lists three) (ring k))
  | 0 => .refl _
  | k + 1 => (ways k).trans (step (lists three) (ring k) (letter k))

lemma ways_succ {H : Type} [Group H] (W : Val (G (lists three)) H) (k : ℕ) : W.val (ways (k + 1)) =
    W.val (ways k) * W.val (step (lists three) (ring k) (letter k)) := W.trans _ _

instance hexConn : PathConnectedSpace (G (lists three)) :=
  conn _ (ring 0) fun S h0 h => eq_univ_of_forall fun x => by
    have all (k : ℕ) : ring k ∈ S := by
      induction k with
      | zero => exact h0
      | succ k ih => exact h _ _ ih
    exact ring_idx x ▸ all _

instance threeConn : PathConnectedSpace (G three) :=
  conn _ 0 fun S h0 h => eq_univ_of_forall fun x => by
    have h1 : (1 : Fin 3) ∈ S := h false 0 h0
    have h2 : (2 : Fin 3) ∈ S := h true 1 h1
    fin_cases x <;> assumption

/-- The rank is `12 - 6 + 1 = 7`. -/
theorem hexFree (y : G (lists three)) : Nonempty (FundamentalGroup _ y ≃* FreeGroup (Fin 7)) := by
  let w (x : Equiv.Perm (Fin 3)) : Path (vtx (lists three) (ring 0)) (vtx (lists three) x) :=
    (ways (idx x)).cast rfl (by rw [ring_idx])
  have hw {G' : Type} [Group G'] (W : Val (G (lists three)) G') (x) : W.val (w x) = W.val (ways (idx x)) :=
    W.congr fun _ => rfl
  have hr {G' : Type} [Group G'] (W : Val (G (lists three)) G') (k : Fin 6) :
      W.val (w (ring k)) = W.val (ways k) := by rw [hw, idx_ring]
  obtain ⟨ψ, -⟩ := SharedGraph.free (edges (lists three)) (vtx (lists three)) (vtx_inj _)
    (fun v => ⟨((v, false), false), rfl⟩) (fun a => a.1) (fun a => lists three a.2 a.1)
    (fun a => step (lists three) a.1 a.2) (fun _ _ => rfl) (ring 0) Out w
    (fun W => (hr W 0).trans (W.refl _))
    (fun W a ha => by
      obtain ⟨k, rfl⟩ := not_not.mp ha
      have e1 : W.val (w (ring k)) = W.val (ways k) := hr W k.castSucc
      have e2 : W.val (w (lists three (letter k) (ring k))) = W.val (ways (k + 1)) := hr W k.succ
      dsimp only
      rw [e1, e2, ways_succ, mul_inv_cancel])
    (fun W h x => by
      rw [hw]
      have : ∀ k < 6, W.val (ways k) = 1 := by
        intro k hk
        induction k with
        | zero => exact W.refl _
        | succ k ih =>
          rw [ways_succ, ih (by omega), one_mul]
          exact h (ring k, letter k) (not_not.mpr ⟨⟨k, by omega⟩, rfl⟩)
      exact this _ (idx_lt x))
  have F : {a // Out a} ≃ Fin 7 := Fintype.equivFinOfCardEq seven.1
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y _).trans
    ((MulEquiv.inv' _).trans (ψ.trans (FreeGroup.freeGroupCongr F)))⟩

/-! ### Step 3 -/

/-- `a` is the exchange of the first two of `n = m + 2` sheets, and `b` is the cycle of all. -/
def big (m : ℕ) (b : Bool) : Equiv.Perm (Fin (m + 2)) := cond b (finRotate (m + 2)) (Equiv.swap 0 1)

/-- The graph is connected by the edges `b`. -/
instance bigConn (m : ℕ) : PathConnectedSpace (G (big m)) :=
  conn _ 0 fun S h0 h => eq_univ_of_forall fun x => by
    have all (k : ℕ) (hk : k < m + 2) : (⟨k, hk⟩ : Fin (m + 2)) ∈ S := by
      induction k with
      | zero => exact h0
      | succ k ih =>
        have := h true _ (ih (by omega))
        change finRotate (m + 2) _ ∈ S at this
        rwa [finRotate_of_lt (by omega)] at this
    exact all x x.2

/-- `grp.permutations.two-standard-generators-for-sn`. -/
lemma big_gen (m : ℕ) : Subgroup.closure (range (big m)) = ⊤ := by
  have := Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate (m + 2)) isCycle_finRotate
    supportFinset_finRotate 0
  rw [eq_top_iff, ← this]
  refine Subgroup.closure_mono ?_
  rintro _ (rfl | rfl)
  · exact ⟨true, rfl⟩
  · refine ⟨false, ?_⟩
    rw [finRotate_apply, zero_add]; rfl

theorem partC {n : ℕ} (hn : 1 ≤ n) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧ PathConnectedSpace E ∧
      (∀ y, Nat.card ↥(p ⁻¹' {y}) = n) ∧
      ∀ e₁, p e₁ = point → ∀ y, Nat.card ↥(qh (p := p) e₁ ⁻¹' {y}) = n ! := by
  have all {E : Type} [TopologicalSpace E] {p : E → X} (c : IsCoveringMap p) (e₁ : E)
      [Finite ↥(p ⁻¹' {p e₁})] (top : Closure.P c (p e₁) = ⊤) (hc : Nat.card ↥(p ⁻¹' {p e₁}) = n) (y) :
      Nat.card ↥(qh (p := p) e₁ ⁻¹' {y}) = n ! := by
    obtain ⟨F⟩ := Sheets.sheets (Closure.cq c e₁) y (p e₁)
    refine (Nat.card_congr F).trans ((Closure.card_over c e₁).trans ?_)
    rw [top, ← hc, ← Nat.card_perm]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · -- the identity
    have c : IsCoveringMap (id : X → X) := by
      refine Closure.covering.{0} continuous_id fun y => ⟨univ, Unit, fun _ a => a.1, mem_univ _,
        isOpen_univ, fun _ => continuous_subtypeVal, fun _ _ => rfl, fun _ => ?_, fun e _ => ?_,
        fun _ _ _ _ _ => rfl⟩
      · rw [Subtype.range_val]; exact isOpen_univ
      · exact ⟨(), ⟨e, mem_univ _⟩, rfl⟩
    have one (y : X) : Nat.card ↥((id : X → X) ⁻¹' {y}) = 1 := by
      rw [preimage_id]; simp
    refine ⟨X, inferInstance, id, c, inferInstance, one, fun e₁ _ => ?_⟩
    have : Finite ↥((id : X → X) ⁻¹' {id e₁}) := Nat.finite_of_card_ne_zero (by rw [one]; simp)
    have : Subsingleton ↥((id : X → X) ⁻¹' {id e₁}) := (Nat.card_eq_one_iff_unique.mp (one _)).1
    exact all c e₁ (Subsingleton.elim _ _) (one _)
  · have cnt : Nat.card ↥(pr (big m) ⁻¹' {point}) = m + 2 := by
      rw [← Nat.card_congr (fibre (big m)), Nat.card_fin]
    refine ⟨G (big m), inferInstance, pr (big m), covering _, inferInstance, fun y => ?_,
      fun e₁ h₁ => ?_⟩
    · obtain ⟨F⟩ := Sheets.sheets (covering (big m)) y point
      exact (Nat.card_congr F).trans cnt
    · have : Finite ↥(pr (big m) ⁻¹' {pr (big m) e₁}) := by
        rw [h₁]; exact Finite.of_equiv _ (fibre (big m))
      refine all (covering _) e₁ ?_ (h₁ ▸ cnt)
      rw [h₁]
      refine eq_top_iff.mpr fun π _ => ?_
      have : (fibre (big m)).permCongr.symm π ∈ (act (big m)).range := by
        rw [act_range, big_gen]; exact Subgroup.mem_top _
      obtain ⟨g, hg⟩ := this
      refine ⟨g, Equiv.ext fun x => ?_⟩
      obtain ⟨v, rfl⟩ := (fibre (big m)).surjective x
      rw [monodromy, hg]
      simp

/-- Certifies `x.top.sheets.laid-out.solution`, parts (a), (b) and (c). -/
theorem laidOut :
    -- (a)
    (∀ (E : Type u) (X : Type v) [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X]
      [LocallyPathConnectedSpace X] [PathConnectedSpace E] (p : E → X) (c : IsCoveringMap p) (n : ℕ),
      1 ≤ n → (∀ y, Nat.card ↥(p ⁻¹' {y}) = n) → ∀ e₁ : E,
        ((∀ y, Nat.card ↥(qh (p := p) e₁ ⁻¹' {y}) = n) ↔ IsNormal c) ∧ (n = 2 → IsNormal c)) ∧
    -- (b) the covering with three sheets
    (∃ c : IsCoveringMap (pr three), PathConnectedSpace (G three) ∧
      ∀ b v, c.monodromyPerm point (lp b) (fibre three v) = fibre three (three b v)) ∧
    -- the ring of the six orderings, with two edges between neighbours, alternately `a` and `b`
    ((Function.Bijective fun k : Fin 6 => ring k) ∧ ring 6 = ring 0 ∧
      ∀ k : Fin 6, three (letter k) * ring k = ring (k + 1) ∧
        three (letter k) * ring (k + 1) = ring k) ∧
    (∀ e₁ : G three, pr three e₁ = point →
      -- the closure is the graph of the orderings, and its group is free of rank 7
      SharedC.Iso (qh (p := pr three) e₁) (pr (lists three)) ∧
      ∀ y : Eh (p := pr three) e₁, Nonempty (FundamentalGroup _ y ≃* FreeGroup (Fin 7))) ∧
    -- (c)
    ∀ n : ℕ, 1 ≤ n → ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧
      PathConnectedSpace E ∧ (∀ y, Nat.card ↥(p ⁻¹' {y}) = n) ∧
      ∀ e₁, p e₁ = point → ∀ y, Nat.card ↥(qh (p := p) e₁ ⁻¹' {y}) = n ! := by
  refine ⟨fun E X _ _ _ _ _ p c n hn count e₁ => partA c hn count e₁,
    ⟨covering _, inferInstance, moves three⟩,
    ⟨⟨fun k l => ring_facts.2.1 k l, ring_facts.1⟩, ring_facts.2.2.1, ring_facts.2.2.2⟩,
    fun e₁ h₁ => ?_, fun n => partC⟩
  have iso := orderings three e₁ h₁
  refine ⟨iso, fun y => ?_⟩
  obtain ⟨F, -⟩ := iso
  obtain ⟨f⟩ := N4Turns.SharedGroups.homeo_group F y
  obtain ⟨g⟩ := hexFree (F y)
  exact ⟨f.trans g⟩

end

end Arche.Lessons.Next.N4Sheets.LaidOut
