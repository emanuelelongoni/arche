import Arche.Lessons.NetworkFlows.Uncrossing
import Arche.Lessons.NetworkFlows.GluedTree

/-! Gomory-Hu trees, by dividing at the cheapest cut. -/

namespace Arche.Lessons.NetworkFlows.GomoryHu
open Finset SimpleGraph Arche.Lessons.NetworkFlows.Uncrossing
  Arche.Lessons.NetworkFlows.GluedTree

universe u

open scoped Classical in
/-- The preimage of a set of points of the tree. -/
noncomputable def pre {V I : Type*} [Fintype V] (π : V → I) (K : Set I) : Finset V :=
  univ.filter fun v => π v ∈ K

@[simp] lemma mem_pre {V I : Type*} [Fintype V] {π : V → I} {K : Set I} {v : V} :
    v ∈ pre π K ↔ π v ∈ K := by simp [pre]

/-- The claim for the points `ρ i`, which form the set `R`. -/
def Claim {V I : Type*} [Fintype V] (d : Finset V → ℝ) (ρ : I → V) : Prop :=
  ∃ T : SimpleGraph I, T.IsTree ∧ ∃ π : V → I, (∀ i, π (ρ i) = i) ∧
    ∀ x y, T.Adj x y → d (pre π (side T x y)) = lam d (ρ x) (ρ y)

section Step
variable {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {d : Finset V → ℝ} {ρ : I → V}

/-- Identity on `U`; everything else becomes one new point. -/
def shrink (U : Finset V) (v : V) : Option {x // x ∈ U} := if h : v ∈ U then some ⟨v, h⟩ else none

/-- Step 2, for one side `U` of the cheapest division: shrink the rest to one point and use the
claim for fewer points. -/
lemma half (hd : CutFunction d) (inj : ρ.Injective) {U : Finset V} (hU : Divides U (univ.image ρ))
    (cheapest : ∀ S, Divides S (univ.image ρ) → d U ≤ d S)
    (ih : ∀ {V' I' : Type u} [Fintype V'] [DecidableEq V'] [Fintype I'] [DecidableEq I'] [Nonempty I']
      {d' : Finset V' → ℝ} {ρ' : I' → V'}, CutFunction d' → ρ'.Injective →
      Fintype.card I' < Fintype.card I → Claim d' ρ') :
    ∃ T : SimpleGraph {i // ρ i ∈ U}, T.IsTree ∧ ∃ (p : V → {i // ρ i ∈ U}) (r : {i // ρ i ∈ U}),
      (∀ i, p (ρ i.1) = i) ∧ (∀ v ∉ U, p v = r) ∧
      ∀ x y, T.Adj x y → d (pre p (side T x y)) = lam d (ρ x) (ρ y) := by
  let κ := shrink U
  let d₁ : Finset (Option {x // x ∈ U}) → ℝ := fun S => d (univ.filter fun v => κ v ∈ S)
  have cut₁ : CutFunction d₁ := by
    constructor
    · intro S
      change d _ = d _
      rw [hd.compl]; congr 1; ext; simp
    · intro S T
      change d _ + d _ ≤ d _ + d _
      convert hd.submod (univ.filter fun v => κ v ∈ S) (univ.filter fun v => κ v ∈ T) using 3 <;>
        ext <;> simp
  let ρ₁ : {i // ρ i ∈ U} → Option {x // x ∈ U} := fun i => some ⟨ρ i, i.2⟩
  have κρ (i : {i // ρ i ∈ U}) : κ (ρ i) = ρ₁ i := by simp [κ, shrink, ρ₁, i.2]
  have inj₁ : ρ₁.Injective := fun i j h => Subtype.ext (inj (by simpa [ρ₁] using h))
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hU
  obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_inter.mp ha).1
  obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_sdiff.mp hb).1
  have : Nonempty {i // ρ i ∈ U} := ⟨⟨i, (mem_inter.mp ha).2⟩⟩
  have small : Fintype.card {i // ρ i ∈ U} < Fintype.card I :=
    Fintype.card_subtype_lt (x := j) (mem_sdiff.mp hb).2
  -- The smallest values for two points of `U` do not change.
  have same {x y : {i // ρ i ∈ U}} (ne : x ≠ y) : lam d₁ (ρ₁ x) (ρ₁ y) = lam d (ρ x) (ρ y) := by
    apply le_antisymm
    · have mem (z : {i // ρ i ∈ U}) : ρ z ∈ univ.image ρ ∩ U := by simp [z.2]
      obtain ⟨W, sub, sep, val⟩ := inside hd ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ cheapest (mem x) (mem y)
        (fun h => ne (Subtype.ext (inj h)))
      have back : (univ.filter fun v => κ v ∈ W.image κ) = W := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_image]
        refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
        rintro ⟨w, hw, e⟩
        have hwU := sub hw
        by_cases hv : v ∈ U
        · have : w = v := by simpa [κ, shrink, hwU, hv] using e
          exact this ▸ hw
        · simp [κ, shrink, hwU, hv] at e
      rw [← val, ← back]
      apply lam_le d₁
      rw [← κρ, ← κρ]
      rw [← back] at sep
      simpa [Separates] using sep
    · obtain ⟨S, sep, val⟩ := lam_attained d₁ (inj₁.ne ne)
      rw [← val]
      apply lam_le d
      simpa [Separates, κρ] using sep
  obtain ⟨T, tree, π, sect, values⟩ := ih cut₁ inj₁ small
  refine ⟨T, tree, π ∘ κ, π none, fun i => by simp [κρ, sect], fun v hv => by simp [κ, shrink, hv],
    fun x y h => ?_⟩
  rw [← same h.ne, ← values x y h]
  change d _ = d _
  congr 1; ext; simp

omit [Fintype I] [DecidableEq I] in
/-- Step 3 for an edge of one of the two trees. -/
lemma oldEdge {I₁ I₂ : Type*} {f : I₁ ↪ I} {g : I₂ ↪ I} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {r₁ : I₁} {r₂ : I₂} (hd : CutFunction d) (apart : ∀ a b, f a ≠ g b)
    (t₁ : T₁.IsTree) (t : (glue f g T₁ T₂ r₁ r₂).IsTree)
    {U : Finset V} {p : V → I₁} {q : V → I₂} {π : V → I} (on : ∀ v ∈ U, π v = f (p v))
    (off : ∀ v ∉ U, π v = g (q v)) (const : ∀ v ∉ U, p v = r₁)
    (values : ∀ x y, T₁.Adj x y → d (pre p (side T₁ x y)) = lam d (ρ (f x)) (ρ (f y)))
    {x y : I₁} (h : T₁.Adj x y) :
    d (pre π (side (glue f g T₁ T₂ r₁ r₂) (f x) (f y))) = lam d (ρ (f x)) (ρ (f y)) := by
  -- First the case that `r₁` is on the side of `y`.
  have main {x y : I₁} (h : T₁.Adj x y) (out : r₁ ∉ side T₁ x y) :
      d (pre π (side (glue f g T₁ T₂ r₁ r₂) (f x) (f y))) = lam d (ρ (f x)) (ρ (f y)) := by
    rw [glue_side apart out, ← values x y h]
    congr 1
    ext v
    rw [mem_pre, mem_pre]
    by_cases hv : v ∈ U
    · rw [on v hv, f.injective.mem_set_image]
    · rw [off v hv, const v hv]
      refine ⟨?_, fun k => (out k).elim⟩
      rintro ⟨a, -, e⟩
      exact (apart _ _ e).elim
  by_cases out : r₁ ∈ side T₁ x y
  · have adj : (glue f g T₁ T₂ r₁ r₂).Adj (f x) (f y) := glue_adj.mpr (.inl ⟨_, _, h, rfl, rfl⟩)
    rw [lam_symm, ← main h.symm (fun k => (side_compl t₁ h r₁).mp k out), hd.compl]
    congr 1
    ext v
    rw [mem_compl, mem_pre, mem_pre, side_compl t adj]
  · exact main h out

end Step

/-- Steps 2 and 3: the claim, by induction on the number of points of `R`. -/
theorem claim (n : ℕ) : ∀ {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Nonempty I] {d : Finset V → ℝ} {ρ : I → V}, CutFunction d → ρ.Injective →
    Fintype.card I = n → Claim d ρ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V I _ _ _ _ _ d ρ hd inj hn
  classical
  rcases subsingleton_or_nontrivial I with one | more
  · let i := Classical.arbitrary I
    exact ⟨⊥, IsTree.of_subsingleton, fun _ => i, fun _ => Subsingleton.elim _ _,
      fun x y h => (h.ne (Subsingleton.elim x y)).elim⟩
  -- The cheapest division.
  obtain ⟨i, j, ij⟩ := exists_pair_ne I
  have some : (univ.filter fun S => Divides S (univ.image ρ)).Nonempty := by
    refine ⟨{ρ i}, mem_filter.mpr ⟨mem_univ _, ⟨ρ i, by simp⟩, ⟨ρ j, ?_⟩⟩⟩
    simp [inj.eq_iff, ij.symm]
  obtain ⟨U, hU, least⟩ := exists_min_image _ d some
  replace hU := (mem_filter.mp hU).2
  replace least : ∀ S, Divides S (univ.image ρ) → d U ≤ d S :=
    fun S h => least S (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hU' : Divides Uᶜ (univ.image ρ) := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hU
    rw [mem_inter] at ha
    rw [mem_sdiff] at hb
    exact ⟨⟨b, by simpa using hb⟩, ⟨a, by simpa using ha⟩⟩
  have smaller : ∀ {V' I' : Type u} [Fintype V'] [DecidableEq V'] [Fintype I'] [DecidableEq I']
      [Nonempty I'] {d' : Finset V' → ℝ} {ρ' : I' → V'}, CutFunction d' → ρ'.Injective →
      Fintype.card I' < Fintype.card I → Claim d' ρ' :=
    fun h k l => ih _ (hn ▸ l) h k rfl
  obtain ⟨T₁, t₁, p, r₁, sect₁, const₁, val₁⟩ := half hd inj hU least smaller
  obtain ⟨T₂, t₂, q, r₂, sect₂, const₂, val₂⟩ :=
    half hd inj hU' (fun S h => by rw [← hd.compl]; exact least S h) smaller
  let f : {i // ρ i ∈ U} ↪ I := Function.Embedding.subtype _
  let g : {i // ρ i ∈ Uᶜ} ↪ I := Function.Embedding.subtype _
  have apart : ∀ a b, f a ≠ g b := fun a b e =>
    (mem_compl.mp b.2) (by have := a.2; rwa [show a.1 = b.1 from e] at this)
  have cover : ∀ i, (∃ a, f a = i) ∨ ∃ b, g b = i := fun i => by
    by_cases h : ρ i ∈ U
    · exact .inl ⟨⟨i, h⟩, rfl⟩
    · exact .inr ⟨⟨i, mem_compl.mpr h⟩, rfl⟩
  have tree : (glue f g T₁ T₂ r₁ r₂).IsTree := glue_tree t₁ t₂ cover apart
  let π : V → I := fun v => if v ∈ U then f (p v) else g (q v)
  have on : ∀ v ∈ U, π v = f (p v) := fun v h => by simp [π, h]
  have off : ∀ v ∉ U, π v = g (q v) := fun v h => by simp [π, h]
  have sect : ∀ i, π (ρ i) = i := fun i => by
    by_cases h : ρ i ∈ U
    · rw [on _ h]; exact congrArg f (sect₁ ⟨i, h⟩)
    · rw [off _ h]; exact congrArg g (sect₂ ⟨i, mem_compl.mpr h⟩)
  -- The new edge.
  have new : d (pre π (side (glue f g T₁ T₂ r₁ r₂) (f r₁) (g r₂))) = lam d (ρ (f r₁)) (ρ (g r₂)) := by
    have eq : pre π (Set.range f) = U := by
      ext v
      rw [mem_pre]
      by_cases hv : v ∈ U
      · simp [on v hv, hv]
      · simp only [off v hv, hv, iff_false]
        rintro ⟨a, e⟩
        exact apart _ _ e
    have in₁ : ρ (f r₁) ∈ U := r₁.2
    have in₂ : ρ (g r₂) ∉ U := mem_compl.mp r₂.2
    rw [glue_side_new t₁ apart, eq]
    apply le_antisymm
    · obtain ⟨S, sep, val⟩ := lam_attained d (inj.ne (apart r₁ r₂))
      rw [← val]
      apply least
      by_cases h : ρ (f r₁) ∈ S
      · have h' : ρ (g r₂) ∉ S := fun k => sep ⟨fun _ => k, fun _ => h⟩
        exact ⟨⟨_, mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), h⟩⟩,
          ⟨_, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), h'⟩⟩⟩
      · have h' : ρ (g r₂) ∈ S := by by_contra k; exact sep ⟨fun a => (h a).elim, fun a => (k a).elim⟩
        exact ⟨⟨_, mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), h'⟩⟩,
          ⟨_, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), h⟩⟩⟩
    · exact lam_le d (by simp [Separates, in₁, in₂])
  refine ⟨_, tree, π, sect, fun x y h => ?_⟩
  rcases glue_adj.mp h with ⟨a, b, ab, rfl, rfl⟩ | ⟨a, b, ab, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact oldEdge hd apart t₁ tree on off const₁ val₁ ab
  · have tree' := tree
    rw [glue_comm] at tree' ⊢
    exact oldEdge hd (fun a b => (apart b a).symm) t₂ tree' (U := Uᶜ)
      (fun v hv => off v (mem_compl.mp hv)) (fun v hv => on v (by simpa using hv)) const₂ val₂ ab
  · exact new
  · rw [lam_symm, ← new, hd.compl]
    congr 1
    ext v
    rw [mem_compl, mem_pre, mem_pre, side_compl tree h.symm, not_not]

section Reading
variable {V : Type u} [Fintype V] [DecidableEq V] {d : Finset V → ℝ} {T : SimpleGraph V}

/-- The set `T_{xy}` as a finite set. -/
noncomputable def Side (T : SimpleGraph V) (x y : V) : Finset V := pre id (side T x y)

omit [DecidableEq V] in
lemma mem_Side {x y z : V} : z ∈ Side T x y ↔ (T.deleteEdges {s(x, y)}).Reachable x z := by
  simp [Side, side]

/-- A tree on `V` with `d(T_{xy}) = λ(x,y)` for each edge. -/
def CutTree (d : Finset V → ℝ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ x y, T.Adj x y → d (Side T x y) = lam d x y

/-- Steps 1 and 4: the claim for `R = V`, where `π` is the identity. -/
theorem exists_cutTree [Nonempty V] (hd : CutFunction d) : ∃ T, CutTree d T := by
  obtain ⟨T, tree, π, sect, val⟩ := claim _ (ρ := (id : V → V)) hd Function.injective_id rfl
  obtain rfl : π = id := funext sect
  exact ⟨T, tree, val⟩

omit [Fintype V] [DecidableEq V] in
/-- A set that separates the ends of a walk separates the ends of one of its edges. -/
lemma crossed {S : Finset V} {u v : V} (p : T.Walk u v) (sep : Separates S u v) :
    ∃ x y, s(x, y) ∈ p.edges ∧ Separates S x y := by
  induction p with
  | nil => exact (sep Iff.rfl).elim
  | @cons a b c h p ih =>
    by_cases k : Separates S a b
    · exact ⟨a, b, by simp, k⟩
    · obtain ⟨x, y, m, s⟩ := ih fun e => sep ((not_not.mp k).trans e)
      exact ⟨x, y, by simp [m], s⟩

omit [Fintype V] [DecidableEq V] in
/-- In a tree there is only one path from `u` to `v`. -/
lemma one_path (tree : T.IsTree) {u v : V} (p q : T.Walk u v) (hp : p.IsPath) (hq : q.IsPath) :
    p = q :=
  have := tree.isAcyclic.subsingleton_path u v
  congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : T.Path u v) ⟨q, hq⟩)

/-- Without an edge of the path its ends are no longer connected. -/
lemma path_side (tree : T.IsTree) {u v x y : V} (p : T.Walk u v) (hp : p.IsPath)
    (h : s(x, y) ∈ p.edges) : Separates (Side T x y) u v := by
  have adj : T.Adj x y := p.edges_subset_edgeSet h
  have cutOff : ¬ (T.deleteEdges {s(x, y)}).Reachable u v := by
    rw [reachable_deleteEdges_iff_exists_walk]
    rintro ⟨q, hq⟩
    have e := one_path tree p q.bypass hp q.bypass_isPath
    exact hq (q.edges_bypass_subset_edges (e ▸ h))
  intro both
  by_cases hu : u ∈ Side T x y
  · exact cutOff ((mem_Side.mp hu).symm.trans (mem_Side.mp (both.mp hu)))
  · have flip (z : V) (hz : z ∉ Side T x y) : (T.deleteEdges {s(x, y)}).Reachable y z := by
      have := (side_compl tree adj z).mpr (by simpa [Side] using hz)
      rwa [side, Set.mem_ofPred_eq, Sym2.eq_swap] at this
    exact cutOff ((flip u hu).symm.trans (flip v (mt both.mpr hu)))

/-- Step 5, part (b). -/
theorem read_off (ht : CutTree d T) {u v : V} (ne : u ≠ v) (p : T.Walk u v) (hp : p.IsPath) :
    IsLeast {r | ∃ x y, s(x, y) ∈ p.edges ∧ r = lam d x y} (lam d u v) ∧
    ∀ x y, s(x, y) ∈ p.edges → lam d x y = lam d u v →
      Separates (Side T x y) u v ∧ d (Side T x y) = lam d u v := by
  have upper (x y : V) (h : s(x, y) ∈ p.edges) : lam d u v ≤ lam d x y := by
    rw [← ht.2 x y (p.edges_subset_edgeSet h)]
    exact lam_le d (path_side ht.1 p hp h)
  refine ⟨⟨?_, ?_⟩, fun x y h e => ⟨path_side ht.1 p hp h, ?_⟩⟩
  · obtain ⟨S, sep, val⟩ := lam_attained d ne
    obtain ⟨x, y, h, s⟩ := crossed p sep
    exact ⟨x, y, h, le_antisymm (upper x y h) (val ▸ lam_le d s)⟩
  · rintro _ ⟨x, y, h, rfl⟩
    exact upper x y h
  · rw [ht.2 x y (p.edges_subset_edgeSet h), e]

/-- Step 5, part (c): every value belongs to one of the `n - 1` edges. -/
theorem few_values (ht : CutTree d T) :
    {r | ∃ u v, u ≠ v ∧ r = lam d u v}.ncard ≤ Fintype.card V - 1 := by
  let val : Sym2 V → ℝ := Sym2.lift ⟨lam d, lam_symm d⟩
  have sub : {r | ∃ u v, u ≠ v ∧ r = lam d u v} ⊆ val '' T.edgeSet := by
    rintro _ ⟨u, v, ne, rfl⟩
    obtain ⟨p, hp⟩ := ht.1.connected.preconnected.exists_isPath u v
    obtain ⟨x, y, h, e⟩ := (read_off ht ne p hp).1.1
    exact ⟨s(x, y), p.edges_subset_edgeSet h, e.symm⟩
  have count := ht.1.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at count
  have := (Set.ncard_le_ncard sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  omega

/-- Parts (a), (b) and (c) for a function `d` on the subsets of `V`. In (b) `p` is the path from
`u` to `v`, which is unique. -/
def Holds (d : Finset V → ℝ) : Prop :=
  (∃ T, CutTree d T) ∧
  (∀ T, CutTree d T → ∀ u v, u ≠ v →
    ∃ p : T.Walk u v, p.IsPath ∧ (∀ q : T.Walk u v, q.IsPath → q = p) ∧
      IsLeast {r | ∃ x y, s(x, y) ∈ p.edges ∧ r = lam d x y} (lam d u v) ∧
      ∀ x y, s(x, y) ∈ p.edges → lam d x y = lam d u v →
        Separates (Side T x y) u v ∧ d (Side T x y) = lam d u v) ∧
  {r | ∃ u v, u ≠ v ∧ r = lam d u v}.ncard ≤ Fintype.card V - 1

theorem holds [Nonempty V] (hd : CutFunction d) : Holds d := by
  obtain ⟨T, hT⟩ := exists_cutTree hd
  refine ⟨⟨T, hT⟩, fun T ht u v ne => ?_, few_values hT⟩
  obtain ⟨p, hp⟩ := ht.1.connected.preconnected.exists_isPath u v
  exact ⟨p, hp, fun q hq => one_path ht.1 q p hq hp, read_off ht ne p hp⟩

/-- comb.flows.gomory-hu.proof. For a symmetric capacity, and for every function with the two
properties. -/
theorem gomoryHu [Nonempty V] :
    (∀ c : V → V → ℝ, (∀ x y, 0 ≤ c x y) → (∀ x y, c x y = c y x) →
      Holds (fun S : Finset V => Matchings.Flow.cap c S)) ∧
    ∀ d : Finset V → ℝ, (∀ S, d S = d Sᶜ) → (∀ S T, d (S ∩ T) + d (S ∪ T) ≤ d S + d T) →
      Holds d :=
  ⟨fun _ nonneg symm => holds (cutFunction nonneg symm), fun _ h1 h2 => holds ⟨h1, h2⟩⟩

end Reading
end Arche.Lessons.NetworkFlows.GomoryHu
