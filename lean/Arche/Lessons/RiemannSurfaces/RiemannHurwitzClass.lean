import Arche.Lessons.RiemannSurfaces.RiemannHurwitzFaces

/-! The cocycles on the edges of a space divided into triangles, modulo the functions on the
vertices, give the topological group `H1`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzClass
noncomputable section
open Set Filter Topology
open RiemannHurwitzTriangles RiemannHurwitzEdges RiemannHurwitzTorsors RiemannHurwitzFaces
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [T2Space X] (𝒯 : Triangulation X)

/-- The side of `t` opposite to the corner `l`, as an edge. -/
def E (t : 𝒯.T) (l : Fin 3) : 𝒯.edges :=
  ⟨edge 𝒯 t l, t, {l}ᶜ, by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin], rfl⟩

/-- The sum over the sides of a triangle. -/
def d₁ : (𝒯.edges → k) →ₗ[k] (𝒯.T → k) where
  toFun c t := ∑ l, c (E 𝒯 t l)
  map_add' c c' := by ext t; simp [Finset.sum_add_distrib]
  map_smul' r c := by ext t; simp [Finset.mul_sum]

/-- The potential on the corners of `t`. -/
def pot (t : 𝒯.T) (i : Fin 3) : (𝒯.edges → k) →ₗ[k] k :=
  ![0, LinearMap.proj (E 𝒯 t 2), LinearMap.proj (E 𝒯 t 1)] i

variable {𝒯}

lemma two (a : k) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma pot_side {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) (t : 𝒯.T) (l : Fin 3) :
    pot 𝒯 t (l + 1) c + pot 𝒯 t (l + 2) c = c (E 𝒯 t l) := by
  have h : ∑ l, c (E 𝒯 t l) = 0 := congrFun hc t
  rw [Fin.sum_univ_three] at h
  have a := two (c (E 𝒯 t 1))
  have b := two (c (E 𝒯 t 2))
  fin_cases l
  · change c (E 𝒯 t 2) + c (E 𝒯 t 1) = c (E 𝒯 t 0)
    linear_combination -h + a + b
  · change c (E 𝒯 t 1) + 0 = c (E 𝒯 t 1); ring
  · change 0 + c (E 𝒯 t 2) = c (E 𝒯 t 2); ring

lemma opposite {i j : Fin 3} (h : i ≠ j) :
    ∃ l, ({i, j} : Finset (Fin 3)) = {l}ᶜ ∧ (i = l + 1 ∧ j = l + 2 ∨ i = l + 2 ∧ j = l + 1) := by
  revert i j; decide

lemma sides (l : Fin 3) : l + 1 ≠ l + 2 ∧ ({l + 1, l + 2} : Finset (Fin 3)) = {l}ᶜ := by
  revert l; decide

/-- A side is determined by its corners as points of a common face. -/
lemma edge_common {t t' : 𝒯.T} {z z' : Tri} (e : 𝒯.φ t z = 𝒯.φ t' z') {l l' : Fin 3}
    (hl : ({l}ᶜ : Finset (Fin 3)) ⊆ supp z)
    (h : ∀ i ∈ ({l}ᶜ : Finset (Fin 3)), ∃ i' ∈ ({l'}ᶜ : Finset (Fin 3)),
      𝒯.φ t (corner i) = 𝒯.φ t' (corner i')) : E 𝒯 t l = E 𝒯 t' l' := by
  have sp : supp (side l (1 / 2) (by norm_num) (by norm_num)) = {l}ᶜ :=
    side_supp (by norm_num) (by norm_num)
  obtain ⟨w', -, hw'⟩ := change e (w := side l (1 / 2) (by norm_num) (by norm_num)) (by rwa [sp])
  obtain ⟨c, f⟩ := 𝒯.meet _ _ _ _ hw'
  rw [sp] at c f
  have : supp w' = {l'}ᶜ := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [c, Finset.card_compl, Finset.card_compl]; simp)
    -- each corner of the side `l'` is the image of a corner of the side `l`
    have inj : ∀ i ∈ ({l}ᶜ : Finset (Fin 3)), ∃ i' ∈ ({l'}ᶜ : Finset (Fin 3)) ∩ supp w',
        𝒯.φ t (corner i) = 𝒯.φ t' (corner i') := by
      intro i hi
      obtain ⟨i', h1, h2⟩ := h i hi
      obtain ⟨i'', h3, h4⟩ := change_corner hw'.symm (i := i) (by rwa [sp])
      have : corner i' = corner i'' := 𝒯.inj t' (h2.symm.trans h4.symm)
      have : i' = i'' := by
        have := congrArg supp this
        rwa [supp_corner, supp_corner, Finset.singleton_inj] at this
      exact ⟨i', Finset.mem_inter.mpr ⟨h1, this ▸ h3⟩, h2⟩
    choose! τ hτ eτ using inj
    have : ({l}ᶜ : Finset (Fin 3)).card ≤ (({l'}ᶜ : Finset (Fin 3)) ∩ supp w').card := by
      refine Finset.card_le_card_of_injOn τ hτ fun i hi j hj h => ?_
      have := 𝒯.inj t ((eτ i hi).trans ((congrArg (fun i => 𝒯.φ t' (corner i)) h).trans (eτ j hj).symm))
      have := congrArg supp this
      rwa [supp_corner, supp_corner, Finset.singleton_inj] at this
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := ({l'}ᶜ : Finset (Fin 3)))
      (s₂ := supp w')) (by rw [Finset.card_compl, Finset.card_singleton] at this ⊢; exact this)
    exact Finset.inter_eq_left.mp this
  rw [this] at f
  exact Subtype.ext f.symm

/-- Differences of potentials do not depend on the triangle. -/
lemma pot_common {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) {t t' : 𝒯.T} {z z' : Tri}
    (e : 𝒯.φ t z = 𝒯.φ t' z') {i j i' j' : Fin 3} (hi : i ∈ supp z) (hj : j ∈ supp z)
    (h1 : 𝒯.φ t (corner i) = 𝒯.φ t' (corner i')) (h2 : 𝒯.φ t (corner j) = 𝒯.φ t' (corner j')) :
    pot 𝒯 t i c + pot 𝒯 t j c = pot 𝒯 t' i' c + pot 𝒯 t' j' c := by
  have cinj {s : 𝒯.T} {a b : Fin 3} (h : 𝒯.φ s (corner a) = 𝒯.φ s (corner b)) : a = b := by
    have := congrArg supp (𝒯.inj s h)
    rwa [supp_corner, supp_corner, Finset.singleton_inj] at this
  by_cases ij : i = j
  · subst ij
    obtain rfl := cinj (h1.symm.trans h2)
    rw [two, two]
  · have ij' : i' ≠ j' := by rintro rfl; exact ij (cinj (h1.trans h2.symm))
    have val {s : 𝒯.T} {a b : Fin 3} (h : a ≠ b) : ∃ l, ({a, b} : Finset (Fin 3)) = {l}ᶜ ∧
        pot 𝒯 s a c + pot 𝒯 s b c = c (E 𝒯 s l) := by
      obtain ⟨l, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := opposite h
      · exact ⟨l, h, pot_side hc s l⟩
      · exact ⟨l, h, by rw [add_comm]; exact pot_side hc s l⟩
    obtain ⟨l, a1, a2⟩ := val (s := t) ij
    obtain ⟨l', b1, b2⟩ := val (s := t') ij'
    rw [a2, b2, edge_common e (l := l) (l' := l')]
    · rw [← a1]; exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    · intro m hm
      rw [← a1, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨i', by rw [← b1]; simp, h1⟩
      · exact ⟨j', by rw [← b1]; simp, h2⟩

variable (𝒯)
open scoped Classical in
/-- The family of functions of a cocycle: near `x` the difference of the potentials at the chosen
vertices of `w` and of `x`. -/
def Θ : (𝒯.edges → k) →ₗ[k] (X → X → k) where
  toFun c x w := if h : ∃ t z z', 𝒯.φ t z = x ∧ 𝒯.φ t z' = w then
    pot 𝒯 h.choose (idx 𝒯 h.choose h.choose_spec.choose) c +
      pot 𝒯 h.choose (idx 𝒯 h.choose h.choose_spec.choose_spec.choose) c else 0
  map_add' c c' := by
    ext x w; simp only [Pi.add_apply]; split
    · simp only [map_add]; ring
    · simp
  map_smul' r c := by
    ext x w; simp only [Pi.smul_apply, RingHom.id_apply]; split
    · simp only [map_smul, smul_eq_mul]; ring
    · simp
variable {𝒯}

lemma Θ_eq {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) {t : 𝒯.T} {z z' : Tri}
    (hw : 𝒯.φ t z' ∈ Star 𝒯 (𝒯.φ t z)) :
    Θ 𝒯 c (𝒯.φ t z) (𝒯.φ t z') = pot 𝒯 t (idx 𝒯 t z) c + pot 𝒯 t (idx 𝒯 t z') c := by
  have h : ∃ s y y', 𝒯.φ s y = 𝒯.φ t z ∧ 𝒯.φ s y' = 𝒯.φ t z' := ⟨t, z, z', rfl, rfl⟩
  refine Eq.trans (dite_eq_left h) ?_
  generalize_proofs a b
  revert a b
  intro a b
  obtain ⟨h1, h2⟩ := b.choose_spec
  generalize b.choose = y' at *
  generalize a.choose = y at *
  generalize h.choose = s at *
  obtain ⟨z₀, e₀, m₀⟩ := hw t z' rfl
  obtain rfl := 𝒯.inj t e₀
  obtain ⟨y₀, f₀, n₀⟩ := hw s y' h2
  obtain rfl := 𝒯.inj s (f₀.trans h1.symm)
  refine pot_common hc h2 (n₀ (idx_mem 𝒯 s _)) (idx_mem 𝒯 s _) ?_ ?_
  · rw [idx_vert, idx_vert, h1]
  · rw [idx_vert, idx_vert, h2]

lemma Θ_fam {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) : Θ 𝒯 c ∈ Fam X := by
  intro x
  filter_upwards [eventually_eventually_nhds.mpr (star_nhds 𝒯 x), star_nhds 𝒯 x] with y hy hy'
  refine ⟨Θ 𝒯 c x y, ?_⟩
  filter_upwards [hy, star_nhds 𝒯 y] with w h1 h2
  obtain ⟨t, z, rfl⟩ := 𝒯.cover w
  obtain ⟨a, rfl, -⟩ := h1 t z rfl
  obtain ⟨b, rfl, -⟩ := h2 t z rfl
  rw [Θ_eq hc h1, Θ_eq hc h2, Θ_eq hc hy']
  linear_combination -two (pot 𝒯 t (idx 𝒯 t a) c)

/-- The value on an edge is the difference of a function on the vertices if the family comes from
one function. -/
lemma coboundary {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) {h : X → k}
    (hh : ∀ x, ∃ a, ∀ᶠ w in 𝓝 x, Θ 𝒯 c x w = h w + a) (t : 𝒯.T) (l : Fin 3) :
    c (E 𝒯 t l) = h (𝒯.φ t (corner (l + 1))) + h (𝒯.φ t (corner (l + 2))) := by
  have key := const_diff (u := fun w => h (𝒯.φ t w) + pot 𝒯 t (idx 𝒯 t w) c) (fun a => by
    obtain ⟨b, hb⟩ := hh (𝒯.φ t a)
    refine ⟨b + pot 𝒯 t (idx 𝒯 t a) c, ?_⟩
    filter_upwards [(𝒯.cont t).continuousAt.eventually hb,
      (𝒯.cont t).continuousAt.preimage_mem_nhds (star_nhds 𝒯 (𝒯.φ t a))] with w h1 h2
    rw [Θ_eq hc h2] at h1
    linear_combination -h1 + two (pot 𝒯 t (idx 𝒯 t w) c) - two b) (corner (l + 1)) (corner (l + 2))
  simp only [idx_corner] at key
  rw [← pot_side hc]
  linear_combination key + two (pot 𝒯 t (l + 2) c) - two (h (𝒯.φ t (corner (l + 1))))

/-- Conversely, a difference of a function on the vertices gives a family from one function. -/
lemma of_coboundary {c : 𝒯.edges → k} (hc : d₁ 𝒯 c = 0) {u : X → k}
    (hu : ∀ t l, c (E 𝒯 t l) = u (𝒯.φ t (corner (l + 1))) + u (𝒯.φ t (corner (l + 2)))) :
    Θ 𝒯 c ∈ Triv X := by
  refine ⟨fun w => u (vert 𝒯 w), fun x => ⟨u (vert 𝒯 x), ?_⟩⟩
  have pu (t : 𝒯.T) (i : Fin 3) : pot 𝒯 t i c =
      u (𝒯.φ t (corner i)) + u (𝒯.φ t (corner 0)) := by
    fin_cases i
    · exact (two _).symm
    · change c (E 𝒯 t 2) = _; rw [hu]; exact add_comm _ _
    · change c (E 𝒯 t 1) = _; rw [hu]; rfl
  filter_upwards [star_nhds 𝒯 x] with w hw
  obtain ⟨t, z, rfl⟩ := 𝒯.cover w
  obtain ⟨a, rfl, -⟩ := hw t z rfl
  rw [Θ_eq hc hw, pu, pu, idx_vert, idx_vert]
  linear_combination two (u (𝒯.φ t (corner 0)))

/-! ### Each family comes from a cocycle -/

section onto
variable {g : X → X → k} (hg : g ∈ Fam X)
include hg

/-- The potential of a family on a triangle, as the triangle is simply connected. -/
lemma exists_potential (t : 𝒯.T) : ∃ h : Tri → k, ∀ a, ∃ c, ∀ᶠ b in 𝓝 a,
    g (𝒯.φ t a) (𝒯.φ t b) = h b + c :=
  trivial (pullback (𝒯.cont t) hg)

variable {h : 𝒯.T → Tri → k}
  (hh : ∀ t a, ∃ c, ∀ᶠ b in 𝓝 a, g (𝒯.φ t a) (𝒯.φ t b) = h t b + c)
include hh

/-- On a common face the potentials of two triangles differ by a constant. -/
lemma potential_common {t t' : 𝒯.T} {z z' : Tri} (e : 𝒯.φ t z = 𝒯.φ t' z') {a b a' b' : Tri}
    (ha : supp a ⊆ supp z) (hb : supp b ⊆ supp z) (h1 : 𝒯.φ t a = 𝒯.φ t' a')
    (h2 : 𝒯.φ t b = 𝒯.φ t' b') : h t a + h t b = h t' a' + h t' b' := by
  have mem (w : cl (supp z)) : ∃ w', 𝒯.φ t' w' = 𝒯.φ t w := by
    obtain ⟨w', -, h⟩ := change e w.2; exact ⟨w', h⟩
  choose θ hθ using mem
  have cθ : Continuous θ := by
    rw [(emb 𝒯 t').isInducing.continuous_iff,
      show 𝒯.φ t' ∘ θ = fun w : cl (supp z) => 𝒯.φ t w from funext hθ]
    exact (𝒯.cont t).comp continuous_subtypeVal
  have : PreconnectedSpace (cl (supp z)) := Subtype.preconnectedSpace (cl_connected _)
  have key := const_diff (u := fun w : cl (supp z) => h t w + h t' (θ w)) (fun w => by
    obtain ⟨c, hc⟩ := hh t w
    obtain ⟨c', hc'⟩ := hh t' (θ w)
    refine ⟨c + c', ?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hc,
      cθ.continuousAt.eventually hc'] with v h1 h2
    rw [hθ, hθ, h1] at h2
    linear_combination h2 + two (h t' (θ v)) - two c) ⟨a, ha⟩ ⟨b, hb⟩
  have ea : θ ⟨a, ha⟩ = a' := 𝒯.inj t' ((hθ _).trans h1)
  have eb : θ ⟨b, hb⟩ = b' := 𝒯.inj t' ((hθ _).trans h2)
  simp only [ea, eb] at key
  linear_combination key + two (h t b) - two (h t' a')

theorem onto : ∃ c, d₁ 𝒯 c = 0 ∧ g - Θ 𝒯 c ∈ Triv X := by
  -- the cocycle of the differences of the potentials at the corners
  have ex (e : 𝒯.edges) : ∃ s : 𝒯.T × Fin 3, E 𝒯 s.1 s.2 = e := by
    obtain ⟨_, t, F, hF, rfl⟩ := e
    obtain ⟨l, rfl⟩ := card_two hF
    exact ⟨(t, l), rfl⟩
  choose s hs using ex
  let c : 𝒯.edges → k := fun e => h (s e).1 (corner ((s e).2 + 1)) + h (s e).1 (corner ((s e).2 + 2))
  have cE (t : 𝒯.T) (l : Fin 3) : c (E 𝒯 t l) = h t (corner (l + 1)) + h t (corner (l + 2)) := by
    have hE := hs (E 𝒯 t l)
    change h (s (E 𝒯 t l)).1 (corner ((s (E 𝒯 t l)).2 + 1)) +
      h (s (E 𝒯 t l)).1 (corner ((s (E 𝒯 t l)).2 + 2)) = _
    generalize s (E 𝒯 t l) = r at *
    obtain ⟨t', l'⟩ := r
    dsimp only at hE ⊢
    have sp (l) : supp (side l (1 / 2) (by norm_num) (by norm_num)) = {l}ᶜ :=
      side_supp (by norm_num) (by norm_num)
    have : 𝒯.φ t' (side l' (1 / 2) (by norm_num) (by norm_num)) ∈ edge 𝒯 t l :=
      (Set.ext_iff.mp (congrArg Subtype.val hE) _).mp (mem_image_of_mem _ (sp l'))
    obtain ⟨z, hz, e⟩ := this
    have m1 : l' + 1 ∈ ({l'}ᶜ : Finset (Fin 3)) := by rw [← (sides l').2]; simp
    have m2 : l' + 2 ∈ ({l'}ᶜ : Finset (Fin 3)) := by rw [← (sides l').2]; simp
    obtain ⟨i, hi, e1⟩ := change_corner e.symm (i := l' + 1) (by rwa [sp])
    obtain ⟨j, hj, e2⟩ := change_corner e.symm (i := l' + 2) (by rwa [sp])
    have k := potential_common hg hh e.symm (a := corner (l' + 1)) (b := corner (l' + 2))
      (by rw [supp_corner, sp]; exact Finset.singleton_subset_iff.mpr m1)
      (by rw [supp_corner, sp]; exact Finset.singleton_subset_iff.mpr m2) e1.symm e2.symm
    have ij : i ≠ j := by
      rintro rfl
      have := congrArg supp (𝒯.inj t' (e1.symm.trans e2))
      rw [supp_corner, supp_corner, Finset.singleton_inj] at this
      exact (sides l').1 this
    rw [show supp z = {l}ᶜ from hz, ← (sides l).2, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rw [k]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl ij
    · rfl
    · exact add_comm _ _
    · exact absurd rfl ij
  have hc : d₁ 𝒯 c = 0 := by
    ext t
    change ∑ l, c (E 𝒯 t l) = 0
    rw [Fin.sum_univ_three, cE, cE, cE]
    change h t (corner 1) + h t (corner 2) + (h t (corner 2) + h t (corner 0)) +
      (h t (corner 0) + h t (corner 1)) = 0
    linear_combination two (h t (corner 0)) + two (h t (corner 1)) + two (h t (corner 2))
  have pu (t : 𝒯.T) (i : Fin 3) : pot 𝒯 t i c = h t (corner i) + h t (corner 0) := by
    fin_cases i
    · exact (two _).symm
    · change c (E 𝒯 t 2) = _; rw [cE]; exact add_comm _ _
    · change c (E 𝒯 t 1) = _; rw [cE]; rfl
  refine ⟨c, hc, ?_⟩
  -- the function: the potential, normalised at the chosen vertex
  have ex (x : X) : ∃ r, ∀ t z, 𝒯.φ t z = x → h t z + h t (corner (idx 𝒯 t z)) = r := by
    obtain ⟨t₀, z₀, rfl⟩ := 𝒯.cover x
    refine ⟨h t₀ z₀ + h t₀ (corner (idx 𝒯 t₀ z₀)), fun t z e => ?_⟩
    refine potential_common hg hh e (Finset.Subset.refl _) ?_ e (by rw [idx_vert, idx_vert, e])
    rw [supp_corner]; exact Finset.singleton_subset_iff.mpr (idx_mem 𝒯 t z)
  choose H hH using ex
  refine ⟨H, fun x => ⟨g x x + H x, ?_⟩⟩
  have near : ∀ᶠ y in 𝓝 x, ∀ t w, 𝒯.φ t w = y → ∀ a, 𝒯.φ t a = x →
      g x y = h t w + (g x x + h t a) := by
    refine (near_of 𝒯 (P := fun t w => ∀ a, 𝒯.φ t a = x → g x (𝒯.φ t w) = h t w + (g x x + h t a))
      fun t z e => ?_).mono fun y hy t w e a ea => by rw [← e]; exact hy t w e a ea
    obtain ⟨b, hb⟩ := hh t z
    filter_upwards [hb] with w hw a ea
    obtain rfl := 𝒯.inj t (ea.trans e.symm)
    have h0 := hb.self_of_nhds
    rw [e] at hw h0
    rw [hw, h0]
    linear_combination -two (h t a)
  filter_upwards [near, star_nhds 𝒯 x] with y hy hs
  obtain ⟨t, w, rfl⟩ := 𝒯.cover y
  obtain ⟨a, rfl, -⟩ := hs t w rfl
  rw [Pi.sub_apply, Pi.sub_apply, hy t w rfl a rfl, Θ_eq hc hs, pu, pu, ← hH _ t w rfl,
    ← hH _ t a rfl]
  linear_combination -two (h t (corner 0)) - two (h t (corner (idx 𝒯 t a))) -
    two (h t (corner (idx 𝒯 t w)))

end onto

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzClass
