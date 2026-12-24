import Arche.Lessons.TreeActions.GraphOfGroups

/-! Steps 2 to 5 of grp.trees.structure.proof. -/
namespace Arche.Lessons.TreeActions.Words
open MulAction Graphs SGraph GraphOfGroups GG
open scoped Classical

universe u v w
variable {G : Type w} {V : Type u} {E : Type v} [Group G] [MulAction G V] [MulAction G E]
  {X : SGraph V E} {A : Acts G X}

/-- The graph of groups that is given by a vertex of `X` over each vertex, a subgroup of `G` for each
edge, and the homomorphisms `α_e`. -/
def ofStabilisers (j : Orb G V → V) (Ge : Orb G E → Subgroup G)
    (hr : ∀ e, Ge ((quot A).rev e) = Ge e) (α : ∀ e, Ge e →* stabilizer G (j ((quot A).t e)))
    (hα : ∀ e, Function.Injective (α e)) : GG.{u, v, w, w} (quot A) where
  vert v := stabilizer G (j v)
  edge e := Ge e
  bar e := MulEquiv.subgroupCongr (hr e).symm
  bar_bar e a := by
    have key {H K : Subgroup G} (h : H = K) (x : H) (y : K) (hxy : (x : G) = y) : HEq x y := by
      subst h; exact heq_of_eq (Subtype.ext hxy)
    exact key (by rw [hr, hr]) _ _ rfl
  α := α
  injective := hα

/-- An orientation: one direction of each edge. -/
lemma exists_orientation (Y : SGraph V E) : ∃ O : Set E, ∀ e, Y.rev e ∈ O ↔ e ∉ O := by
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  refine ⟨{e | e < Y.rev e}, fun e => ?_⟩
  simp only [Set.mem_ofPred_eq, Y.rev_rev, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Y.rev_ne e)⟩

/-- What step 2 constructs. -/
structure Choice (A : Acts G X) (T : (quot A).Sub) (j : Orb G V → V) where
  O : Set (Orb G E)
  /-- the edge `ẽ` over `e` -/
  up : Orb G E → E
  γ : Orb G E → G
  orient : ∀ e, (quot A).rev e ∈ O ↔ e ∉ O
  orb_up : ∀ e, orb G (up e) = e
  start : ∀ e, X.o (up e) = j ((quot A).o e)
  stop : ∀ e, X.t (up e) = γ e • j ((quot A).t e)
  γ_rev : ∀ e, γ ((quot A).rev e) = (γ e)⁻¹
  up_rev : ∀ e, up ((quot A).rev e) = (γ e)⁻¹ • X.rev (up e)
  γ_tree : ∀ e ∈ T.edges, γ e = 1

/-- Step 2. For every edge `e` of the graph of the orbits there are `ẽ` and `γ_e`. -/
theorem exists_choice {T : (quot A).Sub} {S : X.Sub} (hS : Lifts A T S) (j : Orb G V → V)
    (hj : ∀ v, j v ∈ S.verts ∧ orb G (j v) = v) : Nonempty (Choice A T j) := by
  obtain ⟨O, hO⟩ := exists_orientation (quot A)
  have one (e : Orb G E) : ∃ (f : E) (g : G), orb G f = e ∧ X.o f = j ((quot A).o e) ∧
      X.t f = g • j ((quot A).t e) ∧ (e ∈ T.edges → g = 1) := by
    by_cases he : e ∈ T.edges
    · obtain ⟨f, hf, rfl⟩ := hS.edges.surjOn he
      exact ⟨f, 1, rfl,
        hS.verts.injOn (S.o_mem f hf) (hj _).1 (by rw [(hj _).2, quot_o]), by
          rw [one_smul]
          exact hS.verts.injOn (S.o_mem _ (S.rev_mem f hf)) (hj _).1 (by rw [(hj _).2]; rfl),
        fun _ => rfl⟩
    · obtain ⟨f, rfl, hf⟩ := edge_at A e (j ((quot A).o e)) (hj _).2.symm
      obtain ⟨g, hg⟩ := orb_eq.mp (((hj _).2.trans (quot_t A f)).symm :
        orb G (X.t f) = orb G (j ((quot A).t (orb G f))))
      exact ⟨f, g, rfl, hf, hg.symm, fun h => absurd h he⟩
  choose f g h1 h2 h3 h4 using one
  let r := (quot A).rev
  let up e := if e ∈ O then f e else (g (r e))⁻¹ • X.rev (f (r e))
  let γ e := if e ∈ O then g e else (g (r e))⁻¹
  have hr (e) : r (r e) = e := (quot A).rev_rev e
  have pos {e} (h : e ∈ O) : up e = f e ∧ γ e = g e := ⟨ite_eq_left h, ite_eq_left h⟩
  have neg {e} (h : e ∉ O) : up e = (g (r e))⁻¹ • X.rev (f (r e)) ∧ γ e = (g (r e))⁻¹ :=
    ⟨ite_eq_right h, ite_eq_right h⟩
  refine ⟨O, up, γ, hO, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e he => ?_⟩
  · by_cases h : e ∈ O
    · rw [(pos h).1, h1]
    · rw [(neg h).1, orb_smul, ← quot_rev A, h1]; exact hr e
  · by_cases h : e ∈ O
    · rw [(pos h).1, h2]
    · rw [(neg h).1, A.o_smul, o_rev, h3, inv_smul_smul]
      exact congrArg j ((quot A).t_rev e)
  · by_cases h : e ∈ O
    · rw [(pos h).1, (pos h).2, h3]
    · rw [(neg h).1, (neg h).2, A.t_smul, t_rev, h2]; rfl
  · by_cases h : e ∈ O
    · have h' : r e ∉ O := fun h' => (hO e).mp h' h
      rw [(pos h).2]
      refine (neg h').2.trans ?_
      rw [hr]
    · rw [(neg h).2, inv_inv]; exact (pos ((hO e).mpr h)).2
  · by_cases h : e ∈ O
    · have h' : r e ∉ O := fun h' => (hO e).mp h' h
      rw [(pos h).1, (pos h).2]
      refine (neg h').1.trans ?_
      rw [hr]
    · rw [(neg h).1, (neg h).2, inv_inv, A.rev_smul, smul_inv_smul, X.rev_rev]
      exact (pos ((hO e).mpr h)).1
  · by_cases h : e ∈ O
    · rw [(pos h).2, h4 e he]
    · rw [(neg h).2, h4 _ (T.rev_mem e he), inv_one]

namespace Choice
variable {T : (quot A).Sub} {j : Orb G V → V} (D : Choice A T j)

/-- `G_e = G_ē` is the stabiliser of `ẽ` for the chosen direction. -/
noncomputable def Ge (e : Orb G E) : Subgroup G :=
  stabilizer G (D.up (if e ∈ D.O then e else (quot A).rev e))

lemma Ge_rev (e : Orb G E) : D.Ge ((quot A).rev e) = D.Ge e := by
  unfold Ge
  by_cases h : e ∈ D.O
  · have h' : (quot A).rev e ∉ D.O := fun h' => (D.orient e).mp h' h
    rw [ite_eq_right h', ite_eq_left h, (quot A).rev_rev]
  · rw [ite_eq_left ((D.orient e).mpr h), ite_eq_right h]

/-- `α_e` is the conjugation with `γ_e` for the chosen direction, and the inclusion for the other
one. -/
noncomputable def δ (e : Orb G E) : G := if e ∈ D.O then D.γ e else 1

/-- The image of `α_e` is the stabiliser of the edge over `ē`. -/
lemma mem_stab (e : Orb G E) (g : G) :
    g ∈ stabilizer G (D.up ((quot A).rev e)) ↔ D.δ e * g * (D.δ e)⁻¹ ∈ D.Ge e := by
  unfold δ Ge
  by_cases h : e ∈ D.O
  · rw [ite_eq_left h, ite_eq_left h, D.up_rev, mem_stabilizer_iff, mem_stabilizer_iff,
      ← A.rev_smul, ← A.rev_smul, mul_smul, mul_smul,
      (show Function.Injective X.rev from fun a b h => by rw [← X.rev_rev a, h, X.rev_rev]).eq_iff,
      smul_eq_iff_eq_inv_smul (D.γ e)]
  · rw [ite_eq_right h, ite_eq_right h]; simp

lemma stab_edge {e : Orb G E} {g : G} (h : g ∈ stabilizer G (D.up ((quot A).rev e))) :
    g ∈ stabilizer G (j ((quot A).t e)) := by
  have h' : g • D.up ((quot A).rev e) = D.up ((quot A).rev e) := h
  have := congrArg X.o h'
  rwa [A.o_smul, D.start] at this

noncomputable def α (e : Orb G E) : D.Ge e →* stabilizer G (j ((quot A).t e)) where
  toFun a := ⟨(D.δ e)⁻¹ * a * D.δ e, D.stab_edge ((D.mem_stab e _).mpr (by
    have : D.δ e * ((D.δ e)⁻¹ * a * D.δ e) * (D.δ e)⁻¹ = a := by group
    rw [this]; exact a.2))⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

lemma α_injective (e : Orb G E) : Function.Injective (D.α e) := by
  intro a b h
  have := congrArg (fun x : stabilizer G _ => (x : G)) h
  simpa [α] using this

/-- The graph of groups. -/
noncomputable abbrev 𝒢 : GG (quot A) := ofStabilisers j D.Ge D.Ge_rev D.α D.α_injective

/-- The relation `γ_e α_e(a) γ_e⁻¹ = α_ē(a)`. -/
lemma conj_α (e : Orb G E) (a : D.Ge e) : D.γ e * (D.α e a : G) * (D.γ e)⁻¹ =
    (D.α ((quot A).rev e) (MulEquiv.subgroupCongr (D.Ge_rev e).symm a) : G) := by
  change D.γ e * ((D.δ e)⁻¹ * a * D.δ e) * (D.γ e)⁻¹ =
    (D.δ ((quot A).rev e))⁻¹ * a * D.δ ((quot A).rev e)
  unfold δ
  by_cases h : e ∈ D.O
  · have h' : (quot A).rev e ∉ D.O := fun h' => (D.orient e).mp h' h
    rw [ite_eq_left h, ite_eq_right h']; group
  · rw [ite_eq_right h, ite_eq_left ((D.orient e).mpr h), D.γ_rev]; group

/-! ### Step 3 -/
lemma γ_rel (e : Orb G E) : D.γ ((quot A).rev e) * D.γ e = 1 := by rw [D.γ_rev]; group

/-- The homomorphism on `F` and on the fundamental group. -/
noncomputable def φF : D.𝒢.F →* G :=
  liftF (fun v => (stabilizer G (j v)).subtype) D.γ D.γ_rel D.conj_α
noncomputable def φ : D.𝒢.π T →* G :=
  liftπ (fun v => (stabilizer G (j v)).subtype) D.γ D.γ_rel D.conj_α T D.γ_tree

lemma φF_V (v : Orb G V) (g : stabilizer G (j v)) : D.φF (D.𝒢.fV v g) = g := liftF_fV _ _ _ _ _ _
lemma φF_E (e : Orb G E) : D.φF (D.𝒢.fE e) = D.γ e := liftF_fE _ _ _ _ _
lemma φ_toπ (x : D.𝒢.F) : D.φ (D.𝒢.toπ T x) = D.φF x := rfl

include D in
/-- Step 3. The homomorphism is surjective, because the graph is connected. -/
theorem surjective (hX : X.IsTree) (hj : ∀ v, orb G (j v) = v) : Function.Surjective D.φ := by
  let H := D.φ.range
  have hV (v) (g : G) (hg : g ∈ stabilizer G (j v)) : g ∈ H :=
    ⟨D.𝒢.toπ T (D.𝒢.fV v ⟨g, hg⟩), by rw [φ_toπ, φF_V]⟩
  have hE (e) : D.γ e ∈ H := ⟨D.𝒢.toπ T (D.𝒢.fE e), by rw [φ_toπ, φF_E]⟩
  -- the set `Z` contains each neighbour of its elements
  have next (f : E) (h : ∃ k ∈ H, ∃ v, X.o f = k • j v) : ∃ k ∈ H, ∃ v, X.t f = k • j v := by
    obtain ⟨k, hk, v, hf⟩ := h
    obtain ⟨g, hg⟩ := orb_eq.mp (D.orb_up (orb G (k⁻¹ • f))).symm
    have h1 : X.o (k⁻¹ • f) = j v := by rw [A.o_smul, hf, inv_smul_smul]
    have h2 : (quot A).o (orb G (k⁻¹ • f)) = v := by rw [quot_o, h1, hj]
    have hg' : g ∈ stabilizer G (j v) := by
      rw [← hg, A.o_smul, D.start, h2] at h1; exact h1
    refine ⟨k * g * D.γ (orb G (k⁻¹ • f)), mul_mem (mul_mem hk (hV v g hg')) (hE _),
      (quot A).t (orb G (k⁻¹ • f)), ?_⟩
    rw [mul_smul, ← D.stop, ← A.t_smul, mul_smul, hg, smul_inv_smul]
  have all (l : List E) : ∀ x y, X.IsPath x l y → (∃ k ∈ H, ∃ v, x = k • j v) →
      ∃ k ∈ H, ∃ v, y = k • j v := by
    induction l with
    | nil => rintro x y rfl h; exact h
    | cons e l ih => rintro x y ⟨rfl, hp⟩ h; exact ih _ y hp (next e h)
  intro g
  obtain ⟨x, -⟩ := hX.nonempty
  let v := orb G x
  obtain ⟨l, -, hp⟩ := hX.connected (j v) trivial (g • j v) trivial
  obtain ⟨h, hh, v', e⟩ := all l _ _ hp ⟨1, one_mem _, v, (one_smul _ _).symm⟩
  have hv : v = v' := by
    have := congrArg (orb G) e
    rwa [orb_smul, orb_smul, hj, hj] at this
  have : h⁻¹ * g ∈ stabilizer G (j v) := by
    rw [mem_stabilizer_iff, mul_smul, e, ← hv, inv_smul_smul]
  have := mul_mem hh (hV v _ this)
  rwa [mul_inv_cancel_left] at this

/-! ### Step 4: words are paths -/
/-- The class of `g` in `F`, for `g` in the vertex group of `v`. -/
noncomputable def i (v : Orb G V) (g : G) : D.𝒢.F :=
  if h : g ∈ stabilizer G (j v) then D.𝒢.fV v ⟨g, h⟩ else 1

lemma i_mem {v : Orb G V} {g : G} (h : g ∈ stabilizer G (j v)) : D.i v g = D.𝒢.fV v ⟨g, h⟩ :=
  dite_eq_left h
lemma i_mul {v : Orb G V} {g h : G} (hg : g ∈ stabilizer G (j v)) (hh : h ∈ stabilizer G (j v)) :
    D.i v (g * h) = D.i v g * D.i v h := by
  rw [i_mem D hg, i_mem D hh, i_mem D (mul_mem hg hh)]
  exact map_mul (D.𝒢.fV v) ⟨g, hg⟩ ⟨h, hh⟩
lemma i_one (v : Orb G V) : D.i v 1 = 1 := by rw [i_mem D (one_mem _)]; exact map_one _

/-- The word `g₀ e₁ g₁ ⋯ eₙ gₙ` is given by the list of the pairs `(gᵢ₋₁, eᵢ)` and by `gₙ`. -/
noncomputable def value : Orb G V → List (G × Orb G E) → G → D.𝒢.F
  | u, [], z => D.i u z
  | u, (g, e) :: l, z => D.i u g * D.𝒢.fE e * value ((quot A).t e) l z

/-- The edges form a path from `u` to `v`, and the elements are in the vertex groups. -/
def Valid (A : Acts G X) (j : Orb G V → V) : Orb G V → List (G × Orb G E) → Orb G V → G → Prop
  | u, [], v, z => u = v ∧ z ∈ stabilizer G (j u)
  | u, (g, e) :: l, v, z =>
    (quot A).o e = u ∧ g ∈ stabilizer G (j u) ∧ Valid A j ((quot A).t e) l v z

/-- The products of this form for closed paths are closed under multiplication. -/
lemma valid_append (l : List (G × Orb G E)) : ∀ {u v w l' z z'}, Valid A j u l v z →
    Valid A j v l' w z' →
    ∃ l'' z'', Valid A j u l'' w z'' ∧ D.value u l'' z'' = D.value u l z * D.value v l' z' := by
  induction l with
  | nil =>
    rintro u v w (_ | ⟨⟨g, e⟩, l'⟩) z z' ⟨rfl, hz⟩ h'
    · obtain ⟨rfl, hz'⟩ := h'
      exact ⟨[], z * z', ⟨rfl, mul_mem hz hz'⟩, D.i_mul hz hz'⟩
    · obtain ⟨he, hg, h'⟩ := h'
      refine ⟨(z * g, e) :: l', z', ⟨he, mul_mem hz hg, h'⟩, ?_⟩
      simp only [value, D.i_mul hz hg, mul_assoc]
  | cons x l ih =>
    obtain ⟨g, e⟩ := x
    rintro u v w l' z z' ⟨he, hg, h⟩ h'
    obtain ⟨l'', z'', h1, h2⟩ := ih h h'
    exact ⟨(g, e) :: l'', z'', ⟨he, hg, h1⟩, by simp only [value, h2, mul_assoc]⟩

/-- A path in the tree `T` gives a word whose class is `1`. -/
lemma tree_path (l : List (Orb G E)) : ∀ u v, (quot A).IsPath u l v → (∀ e ∈ l, e ∈ T.edges) →
    Valid A j u (l.map fun e => (1, e)) v 1 ∧
      D.𝒢.toπ T (D.value u (l.map fun e => (1, e)) 1) = 1 := by
  induction l with
  | nil => rintro u v rfl _; exact ⟨⟨rfl, one_mem _⟩, by simp [value, i_one]⟩
  | cons e l ih =>
    rintro u v ⟨he, hp⟩ hl
    obtain ⟨h1, h2⟩ := ih _ v hp fun f hf => hl f (List.mem_cons_of_mem _ hf)
    refine ⟨⟨he, one_mem _, h1⟩, ?_⟩
    rw [List.map_cons, value, map_mul, map_mul, h2, i_one, toπ_edge (hl e List.mem_cons_self)]
    simp

/-- Step 4, first part. Each element of the fundamental group is the class of a word for a closed
path from `P` to `P`. -/
theorem word (hT : T.IsTree) (hT' : T.verts = Set.univ) (P : Orb G V) (x : D.𝒢.π T) :
    ∃ l z, Valid A j P l P z ∧ D.𝒢.toπ T (D.value P l z) = x := by
  have path (u v) : ∃ l, Valid A j u l v 1 ∧ D.𝒢.toπ T (D.value u l 1) = 1 := by
    obtain ⟨l, hl, hp⟩ := hT.connected u (by rw [hT']; trivial) v (by rw [hT']; trivial)
    exact ⟨_, D.tree_path l u v hp hl⟩
  -- a word from `u` to `v` is completed to a closed path in `T`
  have close {u v l z} (h : Valid A j u l v z) : ∃ l' z', Valid A j P l' P z' ∧
      D.𝒢.toπ T (D.value P l' z') = D.𝒢.toπ T (D.value u l z) := by
    obtain ⟨c, hc, ec⟩ := path P u
    obtain ⟨c', hc', ec'⟩ := path v P
    obtain ⟨l₁, z₁, h₁, e₁⟩ := D.valid_append c hc h
    obtain ⟨l₂, z₂, h₂, e₂⟩ := D.valid_append l₁ h₁ hc'
    exact ⟨l₂, z₂, h₂, by rw [e₂, e₁, map_mul, map_mul, ec, ec', one_mul, mul_one]⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
  induction x using induction_F with
  | one => exact ⟨[], 1, ⟨rfl, one_mem _⟩, by simp [value, i_one]⟩
  | hV v g =>
    obtain ⟨l, z, h, e⟩ := close (u := v) (v := v) (l := []) (z := (g : stabilizer G (j v)).1) ⟨rfl, g.2⟩
    refine ⟨l, z, h, e.trans ?_⟩
    rw [value, i_mem D g.2]; rfl
  | hE e =>
    obtain ⟨l, z, h, e'⟩ := close (l := [(1, e)]) (z := 1) ⟨rfl, one_mem _, rfl, one_mem _⟩
    refine ⟨l, z, h, e'.trans ?_⟩
    simp only [value, i_one, one_mul, mul_one]; rfl
  | mul x y hx hy =>
    obtain ⟨l, z, h, e⟩ := hx
    obtain ⟨l', z', h', e'⟩ := hy
    obtain ⟨l'', z'', h'', e''⟩ := D.valid_append l h h'
    exact ⟨l'', z'', h'', by rw [e'', map_mul, e, e', map_mul]⟩

/-- The image of a word in `G`. -/
def image : List (G × Orb G E) → G → G
  | [], z => z
  | (g, e) :: l, z => g * D.γ e * image l z

lemma φF_value (l : List (G × Orb G E)) : ∀ {u v z}, Valid A j u l v z →
    D.φF (D.value u l z) = D.image l z := by
  induction l with
  | nil => rintro u v z ⟨-, hz⟩; rw [value, i_mem D hz, φF_V]; rfl
  | cons x l ih =>
    obtain ⟨g, e⟩ := x
    rintro u v z ⟨-, hg, h⟩
    rw [value, map_mul, map_mul, ih h, i_mem D hg, φF_V, φF_E]; rfl

/-- The path in `X` that belongs to a word. -/
def path : G → List (G × Orb G E) → List E
  | _, [] => []
  | h, (g, e) :: l => (h * g) • D.up e :: path (h * g * D.γ e) l

lemma path_isPath (l : List (G × Orb G E)) : ∀ {u v z} (h : G), Valid A j u l v z →
    X.IsPath (h • j u) (D.path h l) ((h * D.image l z) • j v) := by
  induction l with
  | nil => rintro u v z h ⟨rfl, hz⟩; rw [image, mul_smul, hz]; rfl
  | cons x l ih =>
    obtain ⟨g, e⟩ := x
    rintro u v z h ⟨he, hg, hv⟩
    refine ⟨by rw [A.o_smul, D.start, he, mul_smul, hg], ?_⟩
    have := ih (h * g * D.γ e) hv
    rw [A.t_smul, D.stop, smul_smul, image]
    simpa only [mul_assoc] using this

/-! ### Step 5 -/
/-- Where the path turns back, the element `gᵢ` fixes the edge over `ē`. -/
lemma turn (l : List (G × Orb G E)) : ∀ (h : G) (p : List E) (f : E) (q : List E),
    D.path h l = p ++ f :: X.rev f :: q → ∃ l₁ g e g' l₂,
      l = l₁ ++ (g, e) :: (g', (quot A).rev e) :: l₂ ∧
      g' ∈ stabilizer G (D.up ((quot A).rev e)) := by
  induction l with
  | nil => intro h p f q hp; simp [path] at hp
  | cons x l ih =>
    obtain ⟨g, e⟩ := x
    intro h p f q hp
    rcases p with _ | ⟨f', p⟩
    · rcases l with _ | ⟨⟨g', e'⟩, l⟩
      · simp [path] at hp
      · simp only [path, List.nil_append, List.cons.injEq] at hp
        obtain ⟨rfl, hf, -⟩ := hp
        obtain rfl : e' = (quot A).rev e := by
          have := congrArg (orb G) hf
          rwa [orb_smul, D.orb_up, ← quot_rev A, orb_smul, D.orb_up] at this
        refine ⟨[], g, e, g', l, rfl, ?_⟩
        have h1 : X.rev (D.up e) = D.γ e • D.up ((quot A).rev e) := by
          rw [D.up_rev, smul_inv_smul]
        rw [A.rev_smul, h1, smul_smul, mul_smul] at hf
        exact MulAction.injective _ hf
    · simp only [path, List.cons_append, List.cons.injEq] at hp
      obtain ⟨l₁, g₁, e₁, g₂, l₂, rfl, h2⟩ := ih _ p f q hp.2
      exact ⟨(g, e) :: l₁, g₁, e₁, g₂, l₂, rfl, h2⟩

/-- In `F` the product `e g ē` is an element of the vertex group of `o e`. -/
lemma pinch {e : Orb G E} {g : G} (h : g ∈ stabilizer G (D.up ((quot A).rev e))) :
    ∃ b ∈ stabilizer G (j ((quot A).o e)),
      D.𝒢.fE e * D.i ((quot A).t e) g * D.𝒢.fE ((quot A).rev e) = D.i ((quot A).o e) b := by
  let a : D.Ge e := ⟨_, (D.mem_stab e g).mp h⟩
  have ha : (D.α e a : G) = g := by
    change (D.δ e)⁻¹ * (D.δ e * g * (D.δ e)⁻¹) * D.δ e = g; group
  have key := fE_conj (𝒢 := D.𝒢) e a
  have e1 : D.i ((quot A).t e) g = D.𝒢.fV _ (D.α e a) := by
    rw [← ha]; exact D.i_mem (D.α e a).2
  have e2 (v) (hv : (quot A).t ((quot A).rev e) = v)
      (b : stabilizer G (j ((quot A).t ((quot A).rev e)))) :
      (b : G) ∈ stabilizer G (j v) ∧ D.𝒢.fV _ b = D.i v b := by
    subst hv; exact ⟨b.2, (D.i_mem b.2).symm⟩
  obtain ⟨h1, h2⟩ := e2 _ ((quot A).t_rev e)
    (D.α ((quot A).rev e) (MulEquiv.subgroupCongr (D.Ge_rev e).symm a))
  refine ⟨_, h1, ?_⟩
  rw [fE_rev, e1]
  exact key.trans h2

/-- The word can be shortened there. -/
lemma shorten {g : G} {e : Orb G E} {g' : G} {l₂ : List (G × Orb G E)}
    (hg' : g' ∈ stabilizer G (D.up ((quot A).rev e))) (l₁ : List (G × Orb G E)) :
    ∀ {u v z}, Valid A j u (l₁ ++ (g, e) :: (g', (quot A).rev e) :: l₂) v z →
    ∃ l' z', l'.length = l₁.length + l₂.length ∧ Valid A j u l' v z' ∧
      D.value u l' z' = D.value u (l₁ ++ (g, e) :: (g', (quot A).rev e) :: l₂) z := by
  induction l₁ with
  | nil =>
    rintro u v z ⟨rfl, hg, -, hg'', h⟩
    obtain ⟨b, hb, eb⟩ := D.pinch hg'
    rw [t_rev] at h
    rcases l₂ with _ | ⟨⟨k, f⟩, l₂⟩
    · obtain ⟨rfl, hz⟩ := h
      refine ⟨[], g * b * z, rfl, ⟨rfl, mul_mem (mul_mem hg hb) hz⟩, ?_⟩
      rw [value, D.i_mul (mul_mem hg hb) hz, D.i_mul hg hb, ← eb]
      simp only [List.nil_append, value, t_rev, mul_assoc]
    · obtain ⟨hf, hk, h⟩ := h
      refine ⟨(g * b * k, f) :: l₂, z, by simp, ⟨hf, mul_mem (mul_mem hg hb) hk, h⟩, ?_⟩
      rw [value, D.i_mul (mul_mem hg hb) hk, D.i_mul hg hb, ← eb]
      simp only [List.nil_append, value, t_rev, mul_assoc]
  | cons x l₁ ih =>
    obtain ⟨k, f⟩ := x
    rintro u v z ⟨hf, hk, h⟩
    obtain ⟨l', z', h1, h2, h3⟩ := ih h
    exact ⟨(k, f) :: l', z', by simp [h1]; omega, ⟨hf, hk, h2⟩, by
      simp only [List.cons_append, value, h3]⟩

/-- Step 5. If the image of a word in `G` is `1`, the word is `1` in `F`. -/
theorem word_eq_one (hX : X.IsTree) (P : Orb G V) (n : ℕ) : ∀ l z, l.length = n →
    Valid A j P l P z → D.φF (D.value P l z) = 1 → D.value P l z = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro l z rfl h h1
    have h2 := h1
    rw [D.φF_value l h] at h2
    rcases l with _ | ⟨x, l⟩
    · obtain rfl : z = 1 := h2
      exact D.i_one P
    -- the path is closed, so it turns back somewhere
    have hp := D.path_isPath (x :: l) 1 h
    rw [h2, mul_one, one_smul] at hp
    have hn := hX.turns _ _ (by obtain ⟨g, e⟩ := x; simp [path]) (fun _ _ => trivial) hp
    obtain ⟨p, f, q, hq⟩ := turning _ hn
    obtain ⟨l₁, g, e, g', l₂, hl, hg'⟩ := D.turn _ _ p f q hq
    rw [hl] at h h1 ih ⊢
    obtain ⟨l', z', h3, h4, h5⟩ := D.shorten hg' l₁ h
    rw [← h5] at h1 ⊢
    exact ih _ (by rw [h3]; simp) l' z' rfl h4 h1

theorem injective (hX : X.IsTree) (hT : T.IsTree) (hT' : T.verts = Set.univ) :
    Function.Injective D.φ := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨v, -⟩ := hT.nonempty
  obtain ⟨l, z, h, rfl⟩ := D.word hT hT' v x
  rw [φ_toπ] at hx
  rw [D.word_eq_one hX v _ l z rfl h hx, map_one]
end Choice

/-- Steps 1 to 5. A group `G` acts on a tree `X` without inversions, and `T` is a
maximal subtree of the graph of the orbits.
(a) Some subtree of `X` is mapped bijectively onto `T`.
(b) For each such subtree let `j v` be its vertex over `v`. There is a graph of groups on the graph
of the orbits whose vertex groups are the stabilisers of the `j v` and whose edge groups are
stabilisers of edges of `X`, such that its fundamental group with respect to `T` is isomorphic to
`G`. The isomorphism is the inclusion on each vertex group. -/
theorem structureTheorem (A : Acts G X) (hX : X.IsTree) {T : (quot A).Sub} (hT : T.IsTree)
    (hT' : T.verts = Set.univ) :
    (∃ S : X.Sub, Lifts A T S) ∧
    ∀ S : X.Sub, Lifts A T S → ∀ j : Orb G V → V, (∀ v, j v ∈ S.verts ∧ orb G (j v) = v) →
      ∃ (Ge : Orb G E → Subgroup G) (hr : ∀ e, Ge ((quot A).rev e) = Ge e)
        (α : ∀ e, Ge e →* stabilizer G (j ((quot A).t e))) (hα : ∀ e, Function.Injective (α e)),
        (∀ e, ∃ f : E, Ge e = stabilizer G f) ∧
        ∃ φ : (ofStabilisers j Ge hr α hα).π T ≃* G,
          ∀ v (g : stabilizer G (j v)),
            φ ((ofStabilisers j Ge hr α hα).toπ T ((ofStabilisers j Ge hr α hα).fV v g)) = g := by
  refine ⟨lift_tree hX hT hT', fun S hS j hj => ?_⟩
  obtain ⟨D⟩ := exists_choice hS j hj
  exact ⟨D.Ge, D.Ge_rev, D.α, D.α_injective, fun e => ⟨_, rfl⟩,
    MulEquiv.ofBijective D.φ ⟨D.injective hX hT hT', D.surjective hX fun v => (hj v).2⟩,
    fun v g => D.φF_V v g⟩

end Arche.Lessons.TreeActions.Words
