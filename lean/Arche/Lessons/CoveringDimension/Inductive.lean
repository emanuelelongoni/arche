import Arche.Lessons.CoveringDimension.Embedding
import Arche.Lessons.CoveringDimension.Separation
import Arche.Lessons.CoveringDimension.Subspace

/-!
# All definitions of dimension agree

Certifies `top.dimension.inductive.proof`, with the small inductive dimension of
`top.dimension.small-inductive`. The integer `n ≥ -1` is encoded by `m = n + 1`:
`CovLE X m` is `dim X ≤ n`, and `IndLE m X` is `ind X ≤ n`.
-/

namespace Arche.Lessons.CoveringDimension.Inductive
open Set Metric TopologicalSpace Topology Basic

universe u

/-- The small inductive dimension. `IndLE 0 X` is `ind X ≤ -1` and says that `X` is empty.
`IndLE (n + 1) X` is `ind X ≤ n`: every open `U` around a point `x` contains an open `V` around
`x` whose boundary, the intersection of the closures of `V` and `X ∖ V`, has `ind ≤ n - 1`. -/
def IndLE : ℕ → ∀ (X : Type u) [TopologicalSpace X], Prop
  | 0, X, _ => IsEmpty X
  | m + 1, X, _ => ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IndLE m (closure V ∩ closure Vᶜ : Set X)

/-- The set `D k` of the points of `ℝ^N` with exactly `k` rational coordinates. -/
def D (N k : ℕ) : Set (Fin N → ℝ) := {x | {i | ∃ q : ℚ, x i = q}.encard = k}

/-- The points with the given rational coordinates `q i` for `i ∈ S` and irrational coordinates
elsewhere. -/
def T {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℚ) : Set (Fin N → ℝ) :=
  {x | (∀ i ∈ S, x i = q i) ∧ ∀ i ∉ S, Irrational (x i)}

/-- Step 1 for one piece: boxes with rational end points are clopen and form a base. -/
theorem piece {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℚ) : CovLE (T S q) 1 := by
  refine Zero.covLE_of_base ?_
  intro x U hU hx
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hO x hx
  choose a ha1 ha2 using fun i => exists_rat_btwn (show x.1 i - ε < x.1 i by linarith)
  choose b hb1 hb2 using fun i => exists_rat_btwn (show x.1 i < x.1 i + ε by linarith)
  let C : Set (T S q) := {y | ∀ i ∉ S, (a i : ℝ) < y.1 i ∧ y.1 i < (b i : ℝ)}
  have hC : C = {y : T S q | ∀ i ∉ S, (a i : ℝ) ≤ y.1 i ∧ y.1 i ≤ (b i : ℝ)} := by
    ext y
    refine forall₂_congr fun i hi => ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h =>
      ⟨lt_of_le_of_ne h.1 fun he => ?_, lt_of_le_of_ne h.2 fun he => ?_⟩⟩
    · exact y.2.2 i hi ⟨a i, he⟩
    · exact y.2.2 i hi ⟨b i, he.symm⟩
  have co : ∀ i, Continuous fun y : T S q => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtypeVal
  refine ⟨C, ⟨?_, ?_⟩, fun i _ => ⟨ha2 i, hb1 i⟩, fun y hy => hb ?_⟩
  · rw [hC]
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (co i)).and (isClosed_le (co i) continuous_const)
  · simp only [C, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt continuous_const (co i)).and (isOpen_lt (co i) continuous_const)
  · rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i ∈ S
    · rw [y.2.1 i hi, x.2.1 i hi, dist_self]; exact hε
    · rw [Real.dist_eq, abs_lt]
      have := hy i hi
      constructor <;> linarith [ha1 i, hb2 i, this.1, this.2]

/-- Step 1. `dim (D k) ≤ 0`: countably many pieces that are closed in `D k`. -/
theorem covLE_D (N k : ℕ) : CovLE (D N k) 1 := by
  have key : ∀ (S : Finset (Fin N)) (q : Fin N → ℚ) (x : Fin N → ℝ), S.card = k → x ∈ D N k →
      (∀ i ∈ S, x i = q i) → x ∈ T S q := fun S q x hS hx h => by
    refine ⟨h, fun i hi hr => hi ?_⟩
    have he : (S : Set (Fin N)) = {i | ∃ q : ℚ, x i = q} := by
      refine (toFinite _).eq_of_subset_of_encard_le (fun i hi => ⟨q i, h i hi⟩) ?_
      rw [encard_coe_eq_coe_finsetCard, hS]; exact (show _ = (k : ℕ∞) from hx).le
    obtain ⟨r, hr⟩ := hr
    have : i ∈ (S : Set (Fin N)) := he ▸ ⟨r, hr.symm⟩
    exact this
  refine SumTheorem.countable_sum_subset
    (ι := {S : Finset (Fin N) // S.card = k} × (Fin N → ℚ)) (A := fun a => T a.1.1 a.2)
    (fun ⟨S, q⟩ => ?_) (fun ⟨S, q⟩ x hx => ?_) (fun x hx => ?_) fun a => piece _ _
  · have : (Subtype.val ⁻¹' T S.1 q : Set (D N k)) =
        Subtype.val ⁻¹' {x : Fin N → ℝ | ∀ i ∈ S.1, x i = q i} :=
      ext fun x => ⟨fun h => h.1, fun h => key S.1 q x S.2 x.2 h⟩
    rw [this]
    refine IsClosed.preimage continuous_subtypeVal ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · have : {i | ∃ q : ℚ, x i = q} = (S.1 : Set (Fin N)) := by
      ext i
      refine ⟨fun ⟨r, hr⟩ => ?_, fun hi => ⟨q i, hx.1 i hi⟩⟩
      by_contra hi
      exact hx.2 i hi ⟨r, hr.symm⟩
    change _ = _
    rw [this, encard_coe_eq_coe_finsetCard, S.2]
  · classical
    have hf : {i | ∃ q : ℚ, x i = q}.Finite := toFinite _
    let q : Fin N → ℚ := fun i => if h : ∃ q : ℚ, x i = q then h.choose else 0
    have hS : hf.toFinset.card = k := by
      have h : _ = (k : ℕ∞) := hx
      rw [hf.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    refine mem_iUnion.2 ⟨⟨⟨hf.toFinset, hS⟩, q⟩, key _ _ x hS hx fun i hi => ?_⟩
    have hi' : ∃ q : ℚ, x i = q := hf.mem_toFinset.1 hi
    simp only [q, dite_eq_left hi']
    exact hi'.choose_spec

/-- Condition (b): `X` is homeomorphic to a subset of the set of all points of `ℝ^(2n+1)` with at
most `n` rational coordinates. -/
def Embeds (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ f : X → (Fin (2 * n + 1) → ℝ), IsEmbedding f ∧ ∀ x, {i | ∃ q : ℚ, f x i = q}.encard ≤ n

/-- Condition (c): `X` is a union of `m` subsets of dimension at most `0`. -/
def Parts (m : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ Z : Fin m → Set X, ⋃ i, Z i = univ ∧ ∀ i, CovLE (Z i) 1

/-- Step 2, (b) implies (c): the preimages of `D 0, …, D n`. -/
theorem parts_of_embeds {n : ℕ} {X : Type u} [TopologicalSpace X] (h : Embeds n X) :
    Parts (n + 1) X := by
  obtain ⟨f, hf, hr⟩ := h
  refine ⟨fun k => f ⁻¹' D _ k, eq_univ_of_forall fun x => ?_, fun k => ?_⟩
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (hr x))
    have hk' : k ≤ n := by have := hr x; rw [← hk] at this; exact_mod_cast this
    exact mem_iUnion.2 ⟨⟨k, Nat.lt_succ_of_le hk'⟩, hk.symm⟩
  · rw [covLE_congr (hf.homeomorphImage _)]
    exact Subspace.subset_of_subset (image_preimage_subset f _) (covLE_D _ k)

/-- Step 3, (c) implies (d), by induction on the number of parts. -/
theorem ind_of_parts (m : ℕ) : ∀ (X : Type u) [MetricSpace X], Parts m X → IndLE m X := by
  induction m with
  | zero =>
    rintro X _ ⟨Z, hZ, _⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨i, _⟩ := mem_iUnion.1 (hZ ▸ mem_univ x)
    exact i.elim0
  | succ m ih =>
    rintro X _ ⟨Z, hZ, hd⟩ x U hU hx
    obtain ⟨V, W, hV, hW, hVW, hxV, hUW, hZVW, -⟩ := Separation.separation isClosed_singleton
      hU.isClosed_compl (disjoint_singleton_left.2 fun h => h hx) (hd (Fin.last m))
    refine ⟨V, hV, hxV rfl, fun y hy => ?_, ih _ ?_⟩
    · by_contra hn
      exact disjoint_left.1 hVW hy (hUW hn)
    -- the boundary meets neither `V` nor `W`
    have bV : ∀ y ∈ closure V ∩ closure Vᶜ, y ∉ V ∪ W := by
      rintro y ⟨h1, h2⟩ (h | h)
      · rw [hV.isClosed_compl.closure_eq] at h2; exact h2 h
      · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h1 W hW h
        exact disjoint_left.1 hVW hz' hz
    refine ⟨fun i => Subtype.val ⁻¹' Z i.castSucc, eq_univ_of_forall fun y => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hZ ▸ mem_univ y.1)
      induction i using Fin.lastCases with
      | last => exact absurd (hZVW hi) (bV y y.2)
      | cast i => exact mem_iUnion.2 ⟨i, hi⟩
    · have : (Subtype.val ⁻¹' Z i.castSucc : Set (closure V ∩ closure Vᶜ : Set X)) =
          Subtype.val ⁻¹' (Z i.castSucc ∩ (closure V ∩ closure Vᶜ)) :=
        ext fun y => ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
      change CovLE (Subtype.val ⁻¹' Z i.castSucc : Set (closure V ∩ closure Vᶜ : Set X)) 1
      rw [this, SumTheorem.covLE_preimage_iff inter_subset_right]
      exact Subspace.subset_of_subset inter_subset_left (hd _)

/-- Step 4, (d) implies (a): a countable base of sets with small boundaries. The union `Y` of the
boundaries is small by the sum theorem, and the base is clopen on the rest. -/
theorem covLE_of_ind (m : ℕ) : ∀ (X : Type u) [MetricSpace X] [SecondCountableTopology X],
    IndLE m X → CovLE X m := by
  induction m with
  | zero => exact fun X _ _ h => covLE_zero_iff.2 h
  | succ m ih =>
    intro X _ _ h
    have hB : IsTopologicalBasis {V : Set X | IsOpen V ∧ IndLE m (closure V ∩ closure Vᶜ : Set X)} :=
      isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1) fun x U hx hU => by
        obtain ⟨V, hV, hxV, hVU, hi⟩ := h x U hU hx
        exact ⟨V, ⟨hV, hi⟩, hxV, hVU⟩
    obtain ⟨B, hBs, hBc, hBb⟩ := hB.exists_countable
    have := hBc.to_subtype
    let F : B → Set X := fun V => closure V.1 ∩ closure V.1ᶜ
    let Y : Set X := ⋃ V, F V
    have hY : CovLE Y m := SumTheorem.countable_sum_subset (A := F)
      (fun V => (isClosed_closure.inter isClosed_closure).preimage continuous_subtypeVal)
      (fun V => subset_iUnion F V) subset_rfl fun V => ih _ (hBs V.2).2
    have hZ : CovLE (Yᶜ : Set X) 1 := by
      refine Zero.covLE_of_base fun x U hU hx => ?_
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
      obtain ⟨V, hVB, hxV, hVO⟩ := hBb.exists_subset_of_mem_open hx hO
      have hV : IsOpen V := (hBs hVB).1
      have hc : (Subtype.val ⁻¹' V : Set (Yᶜ : Set X)) = Subtype.val ⁻¹' closure V := by
        refine Subset.antisymm (fun y hy => subset_closure hy) fun y hy => ?_
        by_contra hn
        exact y.2 (mem_iUnion.2 ⟨⟨V, hVB⟩, hy, subset_closure hn⟩)
      exact ⟨Subtype.val ⁻¹' V, ⟨hc ▸ isClosed_closure.preimage continuous_subtypeVal,
        hV.preimage continuous_subtypeVal⟩, hxV, fun y hy => hVO hy⟩
    exact Subspace.union (union_compl_self Y) hY hZ

/-- `top.dimension.inductive.proof`. For a separable metric space and `n ≥ 0` the conditions
(a) `dim X ≤ n`, (b) `X` embeds in the set `N n` of the points of `ℝ^(2n+1)` with at most `n`
rational coordinates, (c) `X` is a union of `n + 1` subsets of dimension at most `0`, and
(d) `ind X ≤ n` are equivalent. The last part is `dim X = ind X`: with `m = n + 1`,
`dim X ≤ n` and `ind X ≤ n` are equivalent for all integers `n ≥ -1`. -/
theorem inductive_dimension (X : Type u) [MetricSpace X] [SeparableSpace X] :
    (∀ n : ℕ, [CovLE X (n + 1), Embeds n X, Parts (n + 1) X, IndLE (n + 1) X].TFAE) ∧
    ∀ m : ℕ, CovLE X m ↔ IndLE m X := by
  have := UniformSpace.secondCountable_of_separable X
  have h : ∀ n : ℕ, [CovLE X (n + 1), Embeds n X, Parts (n + 1) X, IndLE (n + 1) X].TFAE := by
    intro n
    tfae_have 1 → 2 := Embedding.embedding n X
    tfae_have 2 → 3 := parts_of_embeds
    tfae_have 3 → 4 := ind_of_parts _ X
    tfae_have 4 → 1 := covLE_of_ind _ X
    tfae_finish
  refine ⟨h, fun m => ?_⟩
  cases m with
  | zero => exact covLE_zero_iff
  | succ n => exact (h n).out 1 4

end Arche.Lessons.CoveringDimension.Inductive
