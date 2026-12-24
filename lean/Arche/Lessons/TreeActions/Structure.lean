import Arche.Lessons.TreeActions.SpecialCases
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! grp.trees.structure.proof: the theorem with its consequences. -/
namespace Arche.Lessons.TreeActions.Structure
open MulAction Graphs SGraph GraphOfGroups GG Monoid Words
open scoped Classical

universe u v w
variable {G : Type w} {V : Type u} {E : Type v} [Group G] [MulAction G V] [MulAction G E]
  {X : SGraph V E}

lemma comp_bijective {ι B K : Type*} [Group K] {N : ι → Type*} [∀ i, Group (N i)]
    {f : ∀ i, N i →* K} {g : B → K} {f' : ∀ i, N i →* G} (φ : K ≃* G)
    (hf : ∀ i x, f' i x = φ (f i x))
    (h : Function.Bijective (Monoid.Coprod.lift (CoprodI.lift f) (FreeGroup.lift g))) :
    Function.Bijective (Monoid.Coprod.lift (CoprodI.lift f') (FreeGroup.lift fun b => φ (g b))) := by
  have key : Monoid.Coprod.lift (CoprodI.lift f') (FreeGroup.lift fun b => φ (g b)) =
      φ.toMonoidHom.comp (Monoid.Coprod.lift (CoprodI.lift f) (FreeGroup.lift g)) := by
    refine Monoid.Coprod.hom_ext (CoprodI.ext_hom _ _ fun v => MonoidHom.ext fun x => ?_)
      (FreeGroup.ext_hom _ _ fun e => ?_)
    · simpa using hf v x
    · simp
  rw [key]
  exact φ.bijective.comp h

/-- If all stabilisers of edges are trivial, `G` is the free product of the stabilisers of one vertex
`j v` over each vertex `v` of the graph of the orbits, and of a free group. -/
theorem trivialEdges (A : Acts G X) (hX : X.IsTree) (h : ∀ (e : E) (g : G), g • e = e → g = 1) :
    ∃ (j : Orb G V → V) (B : Set (Orb G E)) (f : B → G), (∀ v, orb G (j v) = v) ∧
      Function.Bijective (Monoid.Coprod.lift
        (CoprodI.lift fun v => (stabilizer G (j v)).subtype) (FreeGroup.lift f)) := by
  obtain ⟨T, hT, hT'⟩ := exists_maximal_subtree A hX
  obtain ⟨⟨S, hS⟩, hall⟩ := Words.structureTheorem A hX hT hT'
  have hj (v : Orb G V) : ∃ x, x ∈ S.verts ∧ orb G x = v := hS.verts.surjOn (by rw [hT']; trivial)
  choose j hj using hj
  obtain ⟨Ge, hr, α, hα, hs, φ, hφ⟩ := hall S hS j hj
  obtain ⟨B, hB⟩ := SpecialCases.exists_oneDirection T
  have triv (e) : Subsingleton (Ge e) := by
    obtain ⟨f, hf⟩ := hs e
    refine ⟨fun a b => Subtype.ext ?_⟩
    have key (a : Ge e) : (a : G) = 1 := h f a (hf.le a.2)
    rw [key, key]
  have := SpecialCases.trivialEdges (ofStabilisers j Ge hr α hα) T triv hB
  refine ⟨j, B, fun e => φ (toπ _ T (fE _ e.1)), fun v => (hj v).2, ?_⟩
  exact comp_bijective (N := (ofStabilisers j Ge hr α hα).vert)
    (f := fun v => (toπ _ T).comp (fV _ v)) (f' := fun v => (stabilizer G (j v)).subtype) φ
    (fun v g => (hφ v g).symm) this

/-- If only `1` fixes a vertex, `G` is free. -/
theorem free (A : Acts G X) (hX : X.IsTree) (h : ∀ (x : V) (g : G), g • x = x → g = 1) :
    IsFreeGroup G := by
  obtain ⟨j, B, f, -, hb⟩ := trivialEdges A hX fun e g hg =>
    h (X.o e) g (by rw [← A.o_smul, hg])
  refine IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (FreeGroup.lift f) ⟨?_, ?_⟩)
  · intro x y hxy
    refine Monoid.Coprod.inr_injective (M := CoprodI fun v => stabilizer G (j v)) (hb.1 ?_)
    simpa using hxy
  · have triv (v) (a : stabilizer G (j v)) : a = 1 := Subtype.ext (h _ _ a.2)
    intro g
    obtain ⟨x, rfl⟩ := hb.2 g
    rw [← MonoidHom.mem_range]
    induction x using Monoid.Coprod.induction_on with
    | inl x =>
      induction x using CoprodI.induction_on with
      | one => simp
      | of v g =>
        rw [triv _ g, map_one, map_one, map_one]; exact one_mem _
      | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
    | inr x => exact ⟨x, by simp⟩
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

/-- An end of the edge `e`. -/
def fin (X : SGraph V E) (e : E) (i : Bool) : V := if i then X.t e else X.o e

lemma stab_le (A : Acts G X) (e : E) (i : Bool) : stabilizer G e ≤ stabilizer G (fin X e i) := by
  intro g hg
  have hg : g • e = e := hg
  cases i
  · change g • X.o e = X.o e; rw [← A.o_smul, hg]
  · change g • X.t e = X.t e; rw [← A.t_smul, hg]

/-- Let `e` be an edge of `X` whose ends are in different orbits, and suppose that the graph of the
orbits has no other edge. Then `G` is the amalgam of the stabilisers of the two ends of `e` over the
stabiliser of `e`. -/
theorem amalgam (A : Acts G X) (hX : X.IsTree) (e : E) (h1 : orb G (X.o e) ≠ orb G (X.t e))
    (h2 : ∀ f, f = orb G e ∨ f = orb G (X.rev e)) :
    Function.Bijective (PushoutI.lift (φ := fun i => Subgroup.inclusion (stab_le A e i))
      (fun i => (stabilizer G (fin X e i)).subtype) (stabilizer G e).subtype fun _ => rfl) := by
  set L := PushoutI.lift (φ := fun i => Subgroup.inclusion (stab_le A e i))
      (fun i => (stabilizer G (fin X e i)).subtype) (stabilizer G e).subtype fun _ => rfl
  have ends (f : Orb G E) : ∃ i, (quot A).o f = orb G (fin X e i) ∧
      (quot A).t f = orb G (fin X e !i) := by
    rcases h2 f with rfl | rfl
    · exact ⟨false, rfl, rfl⟩
    · exact ⟨true, rfl, by rw [quot_t, t_rev]; rfl⟩
  have finj {i i'} (h : orb G (fin X e i) = orb G (fin X e i')) : i = i' := by
    cases i <;> cases i'
    · rfl
    · exact absurd h h1
    · exact absurd h.symm h1
    · rfl
  -- the graph of the orbits is a tree
  have cover (v : Orb G V) : ∃ i, v = orb G (fin X e i) := by
    have : ∀ l u, (quot A).IsPath u l v → (∃ i, u = orb G (fin X e i)) →
        ∃ i, v = orb G (fin X e i) := by
      intro l
      induction l with
      | nil => rintro u rfl h; exact h
      | cons f l ih =>
        rintro u ⟨-, hp⟩ -
        obtain ⟨i, -, hi⟩ := ends f
        exact ih _ hp ⟨_, hi⟩
    induction v using Quotient.inductionOn with | _ v => ?_
    obtain ⟨l, -, hp⟩ := hX.connected (X.o e) trivial v trivial
    exact this _ _ (orb_path A l _ _ hp) ⟨false, rfl⟩
  have path (Z : Type _) (E' : Type _) (Y : SGraph Z E') (S : Y.Sub) (f : E') (hf : f ∈ S.edges)
      (hS : ∀ u ∈ S.verts, u = Y.o f ∨ u = Y.t f) : ∀ u ∈ S.verts, ∀ v ∈ S.verts,
      ∃ l, (∀ e ∈ l, e ∈ S.edges) ∧ Y.IsPath u l v := by
    intro u hu v hv
    rcases hS u hu with rfl | rfl <;> rcases hS v hv with rfl | rfl
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[f], by simpa using hf, rfl, rfl⟩
    · exact ⟨[Y.rev f], by simpa using S.rev_mem f hf, rfl, Y.t_rev f⟩
    · exact ⟨[], by simp, rfl⟩
  have hT : (quot A).whole.IsTree := by
    refine ⟨⟨orb G (X.o e), trivial⟩, path _ _ _ _ (orb G e) trivial fun u _ => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := cover u
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro u l hl _ hp hr
      have loop (f) (h : (quot A).t f = (quot A).o f) : False := by
        obtain ⟨i, h3, h4⟩ := ends f
        rw [h3, h4] at h
        cases i <;> exact absurd (finj h) (by decide)
      rcases l with _ | ⟨f, _ | ⟨f', l⟩⟩
      · exact hl rfl
      · exact loop f (Eq.trans hp.2 hp.1.symm)
      · have hff : f' ≠ (quot A).rev f := (List.isChain_cons_cons.mp hr).1
        have : f' = f := by
          rcases h2 f with rfl | rfl <;> rcases h2 f' with rfl | rfl
          · rfl
          · exact absurd rfl hff
          · exact absurd (by rw [quot_rev, X.rev_rev]) hff
          · rfl
        subst this
        exact loop f' hp.2.1.symm
  -- the edge `e` is a lift of this tree
  let S : X.Sub := ⟨{X.o e, X.t e}, {e, X.rev e}, by
      rintro _ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl, by
      rintro _ (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (X.rev_rev _)⟩
  have hv (i) : fin X e i ∈ S.verts := by
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv' (x) (hx : x ∈ S.verts) : ∃ i, x = fin X e i := by
    rcases hx with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have ne : orb G e ≠ orb G (X.rev e) := fun h => (quot A).rev_ne (orb G e) h.symm
  have hS : Lifts A (quot A).whole S := by
    refine ⟨sub_tree hX S ⟨_, hv false⟩ (path _ _ X S e (Or.inl rfl) fun u hu => hu),
      ⟨fun _ _ => trivial, ?_, ?_⟩, ⟨fun _ _ => trivial, ?_, ?_⟩⟩
    · intro x hx y hy h
      obtain ⟨i, rfl⟩ := hv' x hx
      obtain ⟨i', rfl⟩ := hv' y hy
      rw [finj h]
    · intro v _
      obtain ⟨i, rfl⟩ := cover v
      exact ⟨_, hv i, rfl⟩
    · rintro _ (rfl | rfl) _ (rfl | rfl) h
      · rfl
      · exact absurd h ne
      · exact absurd h.symm ne
      · rfl
    · intro f _
      rcases h2 f with rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
  obtain ⟨k, hk⟩ := Classical.axiom_of_choice cover
  obtain ⟨Ge, hr, α, hα, -, φ, hφ⟩ := (Words.structureTheorem A hX hT rfl).2 S hS
    (fun v => fin X e (k v)) fun v => ⟨hv _, (hk v).symm⟩
  let 𝒢 := ofStabilisers (fun v => fin X e (k v)) Ge hr α hα
  have hk' (i) : k (orb G (fin X e i)) = i := (finj (hk _)).symm
  -- the elements of the edge groups fix both ends of `e`, so they fix `e`
  have fixes (g : G) (h : ∀ i, g ∈ stabilizer G (fin X e i)) : g ∈ stabilizer G e := by
    have ho : X.o (g • e) = X.o e := (A.o_smul g e).trans (h false)
    have ht : X.t (g • e) = X.t e := (A.t_smul g e).trans (h true)
    have := hX.turns (X.o e) [g • e, X.rev e] (by simp) (fun _ _ => trivial)
      ⟨ho, by rw [ht]; rfl, t_rev X e⟩
    simp only [Reduced, List.isChain_cons_cons, List.isChain_singleton, and_true, not_not] at this
    have h' := congrArg X.rev this
    rw [X.rev_rev, X.rev_rev] at h'
    exact h'.symm
  have both (f) (g : G) (h1 : g ∈ stabilizer G (fin X e (k ((quot A).o f))))
      (h2 : g ∈ stabilizer G (fin X e (k ((quot A).t f)))) : g ∈ stabilizer G e := by
    obtain ⟨i, h3, h4⟩ := ends f
    rw [h3, hk'] at h1
    rw [h4, hk'] at h2
    refine fixes g fun i' => ?_
    rcases Bool.eq_or_eq_not i' i with rfl | rfl
    · exact h1
    · exact h2
  let P := PushoutI fun i => Subgroup.inclusion (stab_le A e i)
  have base (i) (x : stabilizer G (fin X e i)) (hx : (x : G) ∈ stabilizer G e) :
      (PushoutI.of i x : P) = PushoutI.base _ ⟨x, hx⟩ :=
    PushoutI.of_apply_eq_base (fun i => Subgroup.inclusion (stab_le A e i)) i ⟨x, hx⟩
  let ψ : 𝒢.π (quot A).whole →* P := liftπ (𝒢 := 𝒢) (fun v => (PushoutI.of
    (φ := fun i => Subgroup.inclusion (stab_le A e i)) (k v) : stabilizer G _ →* P)) (fun _ => 1)
    (fun _ => one_mul _) (by
      intro f a
      have key : ((α f a : _) : G) = (α ((quot A).rev f) (𝒢.bar f a) : _) := by
        have := congrArg (fun x => φ (𝒢.toπ (quot A).whole x)) (fE_conj (𝒢 := 𝒢) f a)
        simp only [map_mul, map_inv, toπ_edge (𝒢 := 𝒢) (T := (quot A).whole) (e := f) trivial,
          one_mul, inv_one, mul_one] at this
        exact (hφ _ (α f a)).symm.trans (this.trans (hφ _ _))
      have m1 := (α f a).2
      have m2 := (α ((quot A).rev f) (𝒢.bar f a)).2
      rw [← key, t_rev] at m2
      have m := both f _ m2 m1
      rw [one_mul, inv_one, mul_one]
      refine (base _ (α f a) m).trans (Eq.trans ?_ (base _ _ (key ▸ m)).symm)
      exact congrArg _ (Subtype.ext key)) (quot A).whole fun _ _ => rfl
  have ψV (v g) : ψ (𝒢.toπ _ (𝒢.fV v g)) = PushoutI.of (k v) g :=
    (liftπ_toπ _ _ _ _ _ _ _).trans (liftF_fV _ _ _ _ v g)
  have comp (x) : L (ψ x) = φ x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    change L (ψ (𝒢.toπ _ x)) = φ (𝒢.toπ _ x)
    induction x using induction_F with
    | one => simp
    | hV v g => rw [ψV]; exact (PushoutI.lift_of _ _ _ _).trans (hφ v g).symm
    | hE f => rw [toπ_edge (𝒢 := 𝒢) (T := (quot A).whole) (e := f) trivial]; simp
    | mul x y hx hy => simp only [map_mul, hx, hy]
  have onto : Function.Surjective ψ := by
    intro x
    rw [← MonoidHom.mem_range]
    have ho (i) (g : stabilizer G (fin X e i)) : (PushoutI.of i g : P) ∈ ψ.range := by
      have hc : ∀ i', i' = i → ∀ g' : stabilizer G (fin X e i'), (g' : G) = g →
          (PushoutI.of i' g' : P) = PushoutI.of i g := by
        rintro _ rfl g' h; rw [Subtype.ext h]
      let g' : stabilizer G (fin X e (k (orb G (fin X e i)))) := ⟨g, by rw [hk']; exact g.2⟩
      exact ⟨_, (ψV (orb G (fin X e i)) g').trans (hc _ (hk' i) g' rfl)⟩
    induction x using PushoutI.induction_on with
    | of i g => exact ho i g
    | base h =>
      rw [← PushoutI.of_apply_eq_base _ false]; exact ho _ _
    | mul x y hx hy => exact mul_mem hx hy
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := onto x
    obtain ⟨y, rfl⟩ := onto y
    rw [comp, comp] at hxy
    rw [φ.injective hxy]
  · intro g
    exact ⟨ψ (φ.symm g), by rw [comp, MulEquiv.apply_symm_apply]⟩

/-- grp.trees.structure.proof. A group `G` acts on a tree `X` without inversions, and `T` is a
maximal subtree of the graph of the orbits.
(a) Some subtree of `X` is mapped bijectively onto `T`.
(b) For each such subtree let `j v` be its vertex over `v`. There is a graph of groups on the graph
of the orbits whose vertex groups are the stabilisers of the `j v` and whose edge groups are
stabilisers of edges of `X`, such that its fundamental group with respect to `T` is isomorphic to
`G`. The isomorphism is the inclusion on each vertex group.
Consequences: if the graph of the orbits has one edge, the orbit of `e`, and two vertices, `G` is
the amalgam of the stabilisers of the ends of `e` over the stabiliser of `e`; and if only `1` fixes
a vertex, `G` is free. -/
theorem structureTheorem (A : Acts G X) (hX : X.IsTree) :
    (∀ T : (quot A).Sub, T.IsTree → T.verts = Set.univ →
      (∃ S : X.Sub, Lifts A T S) ∧
      ∀ S : X.Sub, Lifts A T S → ∀ j : Orb G V → V, (∀ v, j v ∈ S.verts ∧ orb G (j v) = v) →
        ∃ (Ge : Orb G E → Subgroup G) (hr : ∀ e, Ge ((quot A).rev e) = Ge e)
          (α : ∀ e, Ge e →* stabilizer G (j ((quot A).t e))) (hα : ∀ e, Function.Injective (α e)),
          (∀ e, ∃ f : E, Ge e = stabilizer G f) ∧
          ∃ φ : (ofStabilisers j Ge hr α hα).π T ≃* G, ∀ v (g : stabilizer G (j v)),
            φ ((ofStabilisers j Ge hr α hα).toπ T ((ofStabilisers j Ge hr α hα).fV v g)) = g) ∧
    (∀ e : E, orb G (X.o e) ≠ orb G (X.t e) → (∀ f, f = orb G e ∨ f = orb G (X.rev e)) →
      Function.Bijective (PushoutI.lift (φ := fun i => Subgroup.inclusion (stab_le A e i))
        (fun i => (stabilizer G (fin X e i)).subtype) (stabilizer G e).subtype fun _ => rfl)) ∧
    ((∀ (x : V) (g : G), g • x = x → g = 1) → IsFreeGroup G) :=
  ⟨fun _ hT hT' => Words.structureTheorem A hX hT hT', amalgam A hX, free A hX⟩

end Arche.Lessons.TreeActions.Structure
