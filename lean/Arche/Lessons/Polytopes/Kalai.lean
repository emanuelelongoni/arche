import Arche.Lessons.Polytopes.KalaiDirections

/-! Step 2 of geo.polytopes.kalai.proof: the faces of a simple polytope from its graph. -/

open Set Module
namespace Arche.Lessons.Polytopes.Kalai
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 KalaiDirections

section Graph
variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The condition of Step 2. It uses only the graph. A connected set of vertices is not empty. -/
def Criterion (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  (∀ v ∈ S, {u | u ∈ S ∧ G.Adj v u}.ncard = k) ∧ (G.induce S).Connected ∧
    ∃ O : Direction G, Good O ∧ ∀ u ∉ S, ∀ v ∈ S, ¬ O.rel u v

/-- An isomorphism of graphs carries directions along. -/
def carry (φ : G ≃g G') (O : Direction G) : Direction G' where
  rel x y := O.rel (φ.symm x) (φ.symm y)
  adj x y := by rw [← O.adj, φ.symm.map_adj_iff]
  acyclic x k := by
    refine O.acyclic (φ.symm x) ?_
    exact k.lift φ.symm fun _ _ k => k

lemma weight_carry (φ : G ≃g G') (O : Direction G) : weight (carry φ O) = weight O := by
  rw [weight, weight, ← finsum_comp_equiv φ.symm.toEquiv]
  refine finsum_congr fun v => ?_
  congr 1
  have : {u | (carry φ O).rel u v} = φ '' {u | O.rel u (φ.symm v)} := by
    ext u
    constructor
    · exact fun k => ⟨φ.symm u, k, φ.apply_symm_apply u⟩
    · rintro ⟨u, k, rfl⟩
      change O.rel (φ.symm (φ u)) _
      rwa [φ.symm_apply_apply]
  rw [this, ncard_image_of_injective _ φ.injective]
  rfl

lemma good_carry (φ : G ≃g G') {O : Direction G} (g : Good O) : Good (carry φ O) := fun O' => by
  rw [weight_carry, ← weight_carry φ.symm O']
  exact g _

/-- Step 2. The condition is carried along by an isomorphism of graphs. -/
lemma criterion_carry (φ : G ≃g G') {S : Set V} {k : ℕ} (c : Criterion G S k) :
    Criterion G' (φ '' S) k := by
  obtain ⟨reg, con, O, g, out⟩ := c
  refine ⟨?_, ?_, carry φ O, good_carry φ g, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← reg v hv, ← ncard_image_of_injective _ φ.injective]
    congr 1
    ext u
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, a⟩
      exact ⟨u, ⟨hu, φ.map_adj_iff.mp a⟩, rfl⟩
    · rintro ⟨u, ⟨hu, a⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hu, φ.map_adj_iff.mpr a⟩
  · let f : G.induce S →g G'.induce (φ '' S) :=
      ⟨fun v => ⟨φ v, mem_image_of_mem _ v.2⟩, fun {_ _} a => φ.map_adj_iff.mpr a⟩
    refine con.map f ?_
    rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · rintro u hu _ ⟨v, hv, rfl⟩ k
    refine out (φ.symm u) (fun m => hu ⟨_, m, φ.apply_symm_apply u⟩) v hv ?_
    have k : O.rel (φ.symm u) (φ.symm (φ v)) := k
    rwa [φ.symm_apply_apply] at k

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- Step 2. A linear function that is least on `F`, changed a little such that its values at the
vertices are different. -/
lemma lowest (h : IsPolytope P) {F : Set E} (hF : IsFace P F) :
    ∃ c : E →ₗ[ℝ] ℝ, InjOn c (P.extremePoints ℝ) ∧
      ∀ v ∈ P.extremePoints ℝ, v ∈ F → ∀ w ∈ P.extremePoints ℝ, w ∉ F → c v < c w := by
  have fin := ((twoDescriptions P).2 h).1
  obtain ⟨g, inj⟩ := generic fin
  obtain ⟨-, c, eq⟩ := hF
  -- the function `-c + ε g`
  have val (ε : ℝ) (x : E) : (-c + ε • g) x = -c x + ε * g x := rfl
  have small (v w : E) (lt : c w < c v) :
      ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), -c v + ε * g v < -c w + ε * g w := by
    have den : 0 < |g v - g w| + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr lt) den)] with ε hε
    have h1 : ε * (|g v - g w| + 1) < c v - c w := (lt_div_iff₀ den).mp hε.2
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (g v - g w)) hε.1.le
    linarith [hε.1]
  have out (v w : E) (hv : v ∈ F) (hw : w ∈ P) (n : w ∉ F) : c w < c v := by
    rw [eq] at hv n
    refine lt_of_le_of_ne (hv.2 w hw) fun e => n ⟨hw, fun y hy => (hv.2 y hy).trans e.ge⟩
  have h1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ,
      (c w < c v → -c v + ε * g v < -c w + ε * g w) := by
    refine (Filter.eventually_all_finite fin).mpr fun v _ =>
      (Filter.eventually_all_finite fin).mpr fun w _ => ?_
    by_cases lt : c w < c v
    · filter_upwards [small v w lt] with ε hε _ using hε
    · exact Filter.Eventually.of_forall fun _ k => (lt k).elim
  obtain ⟨ε, sep, pos⟩ := (h1.and self_mem_nhdsWithin).exists
  have pos : 0 < ε := pos
  refine ⟨-c + ε • g, fun v hv w hw e => ?_, fun v hv vF w hw wF => ?_⟩
  · rw [val, val] at e
    rcases lt_trichotomy (c v) (c w) with l | m | l
    · exact absurd e (sep w hw v hv l).ne'
    · rw [m] at e
      exact inj hv hw (mul_left_cancel₀ pos.ne' (add_left_cancel e))
    · exact absurd e (sep v hv w hw l).ne
  · rw [val, val]
    exact sep v hv w hw (out v w vF hw.1 wF)

/-- Step 2, first direction. -/
lemma face_criterion (h : IsPolytope P) (hS : IsSimple P) {F : Set E} (hF : IsFace P F) :
    Criterion (edgeGraph P) (inside P F) (dim F) := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  obtain ⟨c, inj, low⟩ := lowest h hF
  let O : Direction (edgeGraph P) := linear c inj
  have g : Good O := (good_iff h hS O).1.mpr fun F' hF' => linear_sink h inj hF'
  refine ⟨fun v hv => card_near h hS hF hv, ?_, O, g, fun u hu v hv k => ?_⟩
  · obtain ⟨v, one⟩ := ncard_eq_one.mp (linear_sink h inj hF)
    have hv : v ∈ inside P F := (one.symm.subset rfl : v ∈ {v | Sink O F v}).1
    have only (w) (hw : w ∈ inside P F)
        (s : ∀ u ∈ inside P F, (edgeGraph P).Adj u w → O.rel u w) : w = v :=
      one.subset (show w ∈ {v | Sink O F v} from ⟨hw, s⟩)
    have toSink (x) (hx : x ∈ inside P F) :
        ((edgeGraph P).induce (inside P F)).Reachable ⟨x, hx⟩ ⟨v, hv⟩ := by
      have p := path O only hx
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b s _ ih =>
        exact (SimpleGraph.Adj.reachable (G := (edgeGraph P).induce (inside P F))
          (u := ⟨a, hx⟩) (v := ⟨b, s.2.2⟩) ((O.adj a b).mpr (.inl s.1))).trans (ih s.2.2)
    have : Nonempty (inside P F) := ⟨⟨v, hv⟩⟩
    exact ⟨fun x y => (toSink x x.2).trans (toSink y y.2).symm⟩
  · exact lt_asymm k.2 (low v v.2 hv u u.2 hu)

/-- Step 2, the other direction. -/
lemma criterion_face (h : IsPolytope P) (hS : IsSimple P) {S : Set (P.extremePoints ℝ)} {k : ℕ}
    (cr : Criterion (edgeGraph P) S k) : ∃ F, IsFace P F ∧ dim F = k ∧ inside P F = S := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  obtain ⟨reg, con, O, g, out⟩ := cr
  obtain ⟨⟨o, ho⟩⟩ := con.nonempty
  -- some vertex `v` of `S` is a sink of `S`
  obtain ⟨v, hv, sink⟩ := last O ⟨o, ho⟩
  -- the edges at `v` inside `S` belong to a face
  obtain ⟨F, hF, vF, e⟩ := face_near h hS v {u | u ∈ S ∧ (edgeGraph P).Adj v u} fun u hu => hu.2
  have dF : dim F = k := by rw [← card_near h hS hF vF, e, reg v hv]
  have sF : Sink O F v := ⟨vF, fun u hu a => sink u (e.subset ⟨hu, a.symm⟩).1 a⟩
  -- as the direction is good, `v` is the only sink of `F`
  obtain ⟨v', one⟩ := ncard_eq_one.mp ((good_iff h hS O).1.mp g F hF)
  have ev : v = v' := one.subset (show v ∈ {v | Sink O F v} from sF)
  subst ev
  have only (w) (hw : w ∈ inside P F)
      (s : ∀ u ∈ inside P F, (edgeGraph P).Adj u w → O.rel u w) : w = v :=
    one.subset (show w ∈ {v | Sink O F v} from ⟨hw, s⟩)
  -- no edge arrives at `S` from outside, so the vertices of `F` lie in `S`
  have sub : inside P F ⊆ S := by
    intro x hx
    have p := path O only hx
    clear hx
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact hv
    | @head a b s _ ih =>
      by_contra no
      exact out a no b ih s.1
  -- the neighbours in `F` are all neighbours in `S`
  have same (u) (hu : u ∈ inside P F) :
      near P F u = {w | w ∈ S ∧ (edgeGraph P).Adj u w} := by
    refine eq_of_subset_of_ncard_le (fun w hw => ⟨sub hw.1, hw.2⟩) ?_ (toFinite _)
    rw [reg u (sub hu), card_near h hS hF hu, dF]
  refine ⟨F, hF, dF, Subset.antisymm sub fun x hx => ?_⟩
  -- as `S` is connected, `S` is the vertex set of `F`
  obtain ⟨p⟩ := con.preconnected ⟨v, hv⟩ ⟨x, hx⟩
  suffices ∀ a b : S, ((edgeGraph P).induce S).Walk a b → a.1 ∈ inside P F → b.1 ∈ inside P F from
    this _ _ p vF
  intro a b p
  induction p with
  | nil => exact id
  | @cons a b _ s _ ih =>
    exact fun ha => ih ((same a ha).symm.subset ⟨b.2, s⟩ : b.1 ∈ near P F a).1

/-- Step 2. The vertex sets of the faces of dimension `k` are found from the graph alone. -/
theorem criterion_iff (h : IsPolytope P) (hS : IsSimple P) (S : Set (P.extremePoints ℝ)) (k : ℕ) :
    Criterion (edgeGraph P) S k ↔ ∃ F, IsFace P F ∧ dim F = k ∧ inside P F = S := by
  refine ⟨criterion_face h hS, ?_⟩
  rintro ⟨F, hF, rfl, rfl⟩
  exact face_criterion h hS hF

omit [FiniteDimensional ℝ E] in
lemma inside_iff {F : Set E} (hF : IsFace P F) (S : Set (P.extremePoints ℝ)) :
    inside P F = S ↔ F.extremePoints ℝ = Subtype.val '' S := by
  have : F.extremePoints ℝ = Subtype.val '' inside P F := by
    rw [face_vertices hF]
    ext v
    exact ⟨fun k => ⟨⟨v, k.1⟩, k.2, rfl⟩, fun ⟨w, k, e⟩ => e ▸ ⟨w.2, k⟩⟩
  rw [this]
  exact (image_injective.mpr Subtype.val_injective).eq_iff.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- geo.polytopes.kalai.proof. A bijection between the vertices of two simple polytopes that
preserves the edges in both directions sends the vertex sets of the faces of dimension `k` to the
vertex sets of the faces of dimension `k`, and no other sets of vertices to such sets. -/
theorem kalai {P : Set E} {P' : Set E'} (h : IsPolytope P) (hS : IsSimple P) (h' : IsPolytope P')
    (hS' : IsSimple P') (φ : P.extremePoints ℝ ≃ P'.extremePoints ℝ)
    (edges : ∀ v w, Adj P' (φ v) (φ w) ↔ Adj P (v : E) w) (S : Set (P.extremePoints ℝ)) (k : ℕ) :
    (∃ F, IsFace P F ∧ dim F = k ∧ F.extremePoints ℝ = Subtype.val '' S) ↔
      ∃ F', IsFace P' F' ∧ dim F' = k ∧ F'.extremePoints ℝ = Subtype.val '' (φ '' S) := by
  let ψ : edgeGraph P ≃g edgeGraph P' := ⟨φ, fun {v w} => edges v w⟩
  have both : Criterion (edgeGraph P) S k ↔ Criterion (edgeGraph P') (φ '' S) k := by
    refine ⟨criterion_carry ψ, fun c => ?_⟩
    have := criterion_carry ψ.symm c
    have e : ψ.symm '' (φ '' S) = S := φ.symm_image_image S
    rwa [e] at this
  rw [criterion_iff h hS, criterion_iff h' hS'] at both
  constructor
  · rintro ⟨F, hF, d, e⟩
    obtain ⟨F', hF', d', e'⟩ := both.mp ⟨F, hF, d, (inside_iff hF S).mpr e⟩
    exact ⟨F', hF', d', (inside_iff hF' _).mp e'⟩
  · rintro ⟨F, hF, d, e⟩
    obtain ⟨F', hF', d', e'⟩ := both.mpr ⟨F, hF, d, (inside_iff hF _).mpr e⟩
    exact ⟨F', hF', d', (inside_iff hF' _).mp e'⟩

end Arche.Lessons.Polytopes.Kalai
