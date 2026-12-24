import Arche.Lessons.Knots.CodeCount
import Arche.Lessons.Knots.CodeDrawing

/-! Face walks and faces: a connected part with `n ≥ 1` crossings of a drawn code has `n + 2` face
walks, they correspond to the components of the complement, and the two sides of an edge belong to
different walks. The colouring of the plane comes from `CodeParity`, the paths beside the edges from
`CodeSides` and `CodeDrawing`, and the count of the even sets from `CodeCount`. -/
namespace Arche.Lessons.Knots.CodeFaces

open Filter Topology TauCeti CodeSides CodeDrawing CodeParity CodeCount

noncomputable section
open scoped Classical

variable {n : ℕ} {D : PDCode n}

/-- The connected part of the end `h₀`: all ends that come from it by steps `e` and `r`. -/
abbrev part (D : PDCode n) (h₀ : Fin (4 * n)) : Set (Fin (4 * n)) :=
  MulAction.orbit D.toPermutationTriple.monodromyGroup h₀

theorem closed_part (h₀ : Fin (4 * n)) : Closed D (part D h₀) where
  e_mem h hh := by
    obtain ⟨g, rfl⟩ := hh
    exact ⟨⟨_, D.edgePair_mem_monodromyGroup⟩ * g, mul_smul _ _ _⟩
  r_mem h hh := by
    obtain ⟨g, rfl⟩ := hh
    exact ⟨⟨_, D.crossingRotation_mem_monodromyGroup⟩ * g, mul_smul _ _ _⟩

theorem const_part {h₀ : Fin (4 * n)} (g : part D h₀ → ZMod 2)
    (he : ∀ h, g ⟨e D h.1, (closed_part h₀).e_mem _ h.2⟩ = g h)
    (hr : ∀ h, g ⟨r D h.1, (closed_part h₀).r_mem _ h.2⟩ = g h) (h h' : part D h₀) :
    g h = g h' := by
  let g' : Fin (4 * n) → ZMod 2 := fun x => if hx : x ∈ part D h₀ then g ⟨x, hx⟩ else 0
  have K := closed_part (D := D) h₀
  have e0 : ∀ x, g' (e D x) = g' x := fun x => by
    by_cases hx : x ∈ part D h₀
    · simp only [g', hx, K.e_mem _ hx, dite_true]; exact he ⟨x, hx⟩
    · have : e D x ∉ part D h₀ := fun h1 => hx (by
        have := K.e_mem _ h1; simpa [e] using this)
      simp only [g', hx, this, dite_false]
  have r0 : ∀ x, g' (r D x) = g' x := fun x => by
    by_cases hx : x ∈ part D h₀
    · simp only [g', hx, K.r_mem _ hx, dite_true]; exact hr ⟨x, hx⟩
    · have : r D x ∉ part D h₀ := fun h1 => hx (by
        rw [← r_four D x]; exact K.r_mem _ (K.r_mem _ (K.r_mem _ h1)))
      simp only [g', hx, this, dite_false]
  have key : ∀ x : part D h₀, g x = g' h₀ := fun ⟨x, hx⟩ => by
    obtain ⟨m, hm⟩ := id hx
    have := D.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := g') r0 e0 m.2 h₀
    rw [show m.1 h₀ = x from hm] at this
    rw [← this]; simp only [g', hx, dite_true]
  rw [key h, key h']

/-- The crossings of a part. -/
abbrev crossings (D : PDCode n) (K : Set (Fin (4 * n))) : Set (Fin n) := crossingOf D '' K

/-- The face walks of a part. -/
abbrev walks (D : PDCode n) (K : Set (Fin (4 * n))) : Set D.Face := D.face '' K

theorem crossing_mem {K : Set (Fin (4 * n))} (hK : Closed D K) (i : crossings D K) (k : Fin 4) :
    D.crossing i k ∈ K := by
  obtain ⟨_, h, hh, rfl⟩ := i
  rcases same_crossing D (h := h) (crossingOf_crossing D _ k) with E | E | E | E <;>
    simp only [E]
  · exact hh
  · exact hK.r_mem _ hh
  · exact hK.r_mem _ (hK.r_mem _ hh)
  · exact hK.r_mem _ (hK.r_mem _ (hK.r_mem _ hh))

/-- The connected part as the input for the count: its ends are the pairs of a crossing and a
number modulo four. -/
def thePart (D : PDCode n) (h₀ : Fin (4 * n)) : Part (crossings D (part D h₀)) (part D h₀) where
  φ := Equiv.ofBijective
    (fun x => ⟨D.crossing x.1 x.2, crossing_mem (closed_part h₀) x.1 x.2⟩) (by
      constructor
      · rintro ⟨i, k⟩ ⟨j, l⟩ h
        have := (D.crossing_eq_crossing_iff).1 (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext this.1) this.2
      · rintro ⟨h, hh⟩
        obtain ⟨k, hk⟩ := exists_crossing D h
        exact ⟨(⟨crossingOf D h, h, hh, rfl⟩, k), Subtype.ext hk.symm⟩)
  e h := ⟨e D h.1, (closed_part h₀).e_mem _ h.2⟩
  r h := ⟨r D h.1, (closed_part h₀).r_mem _ h.2⟩
  r' h := ⟨r D (r D (r D h.1)), (closed_part h₀).r_mem _ ((closed_part h₀).r_mem _
    ((closed_part h₀).r_mem _ h.2))⟩
  e_e h := Subtype.ext (by simp [e])
  e_ne h E := D.edgePair.apply_ne h.1 (congrArg Subtype.val E)
  r_φ v k := Subtype.ext (r_crossing D v.1 k)
  r_r' h := Subtype.ext (r_four D h.1)
  conn := const_part

/-- The face walk of an end of the part. -/
def walk (h₀ : Fin (4 * n)) (h : part D h₀) : walks D (part D h₀) := ⟨D.face h.1, h.1, h.2, rfl⟩

theorem walk_surjective (h₀ : Fin (4 * n)) : Function.Surjective (walk (D := D) h₀) := by
  rintro ⟨_, h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

theorem walk_step (h₀ : Fin (4 * n)) (h : part D h₀) :
    walk h₀ ((thePart D h₀).e ((thePart D h₀).r h)) = walk h₀ h :=
  Subtype.ext (D.face_facePerm h.1)

/-! ### Step 2 -/

variable (G : Drawing D) {h₀ : Fin (4 * n)}

/-- The sides of the edges with the characteristic function `z`, each one listed once. -/
abbrev Chosen (z : part D h₀ → ZMod 2) :=
  {d : G.Dart (part D h₀) // d.1.1 < e D d.1.1 ∧ z ⟨d.1.1, d.2.1⟩ = 1}

/-- The number, modulo two, of the chosen sides read from `P` is zero: at a bend there are two, and at
a crossing the number is even because the set is even. -/
theorem sum_from [Fintype (G.Dart (part D h₀))] {z : part D h₀ → ZMod 2}
    (hz : (thePart D h₀).Even z) (P : ℝ × ℝ) :
    ∑ d : G.Dart (part D h₀), (if G.pt d.1.1 d.1.2 = P then z ⟨d.1.1, d.2.1⟩ else 0) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : G.Dart (part D h₀) => 0 < d.1.2)]
  have ze (h : Fin (4 * n)) (h1 : h ∈ part D h₀) (h2 : e D h ∈ part D h₀) :
      z ⟨e D h, h2⟩ = z ⟨h, h1⟩ := hz.1 ⟨h, h1⟩
  have bends : ∑ d ∈ Finset.univ.filter (fun d : G.Dart (part D h₀) => 0 < d.1.2),
      (if G.pt d.1.1 d.1.2 = P then z ⟨d.1.1, d.2.1⟩ else 0) = 0 := by
    refine Finset.sum_involution (fun d hd => ⟨(e D d.1.1, G.len d.1.1 - d.1.2),
      (closed_part h₀).e_mem _ d.2.1, by
        have := (Finset.mem_filter.1 hd).2
        simp only [G.len_e]; have := G.len_pos d.1.1; omega⟩) ?_ ?_ ?_ ?_
    · intro d hd
      have := d.2.2
      have e1 : G.pt (e D d.1.1) (G.len d.1.1 - d.1.2) = G.pt d.1.1 d.1.2 := by
        rw [G.pt_e _ _ (by omega)]; congr 1; omega
      simp only [e1, ze _ d.2.1]
      exact self_add _
    · intro d _ _ E
      exact D.edgePair.apply_ne d.1.1 (congrArg (fun x : G.Dart (part D h₀) => x.1.1) E)
    · intro d hd
      have := d.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro d hd
      have := d.2.2
      apply Subtype.ext
      simp only [G.len_e, e, PerfectMatching.apply_apply]
      exact Prod.ext rfl (by simp only; omega)
  have starts : ∑ d ∈ Finset.univ.filter (fun d : G.Dart (part D h₀) => ¬ 0 < d.1.2),
      (if G.pt d.1.1 d.1.2 = P then z ⟨d.1.1, d.2.1⟩ else 0) =
      ∑ h : part D h₀, if G.pos (crossingOf D h) = P then z h else 0 := by
    symm
    refine Finset.sum_bij (fun h _ => G.first h) (by simp [Drawing.first]) ?_ ?_ ?_
    · intro h _ h' _ E
      exact Subtype.ext (congrArg (fun x : G.Dart (part D h₀) => x.1.1) E)
    · intro d hd
      have := (Finset.mem_filter.1 hd).2
      exact ⟨⟨d.1.1, d.2.1⟩, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (by simp only [Drawing.first]; omega))⟩
    · intro h _; simp only [Drawing.first, G.pt_zero]
  rw [bends, starts, zero_add, ← (thePart D h₀).φ.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun v _ => ?_
  have : ∀ k, crossingOf D ((thePart D h₀).φ (v, k)).1 = v.1 := fun k =>
    crossingOf_crossing D v.1 k
  simp only [this]
  split_ifs
  · exact hz.2 v
  · simp

/-- So each point is an end of an even number of the sides of an even set. -/
theorem even_ends {z : part D h₀ → ZMod 2} (hz : (thePart D h₀).Even z) [Fintype (Chosen G z)] :
    EvenEnds (fun i : Chosen G z => (G.sides (closed_part h₀)).s i.1)
      fun i => (G.sides (closed_part h₀)).s ((G.sides (closed_part h₀)).f i.1) := by
  let _ := Fintype.ofFinite (G.Dart (part D h₀))
  intro P
  set S := G.sides (closed_part h₀) with hS
  have zf (d : G.Dart (part D h₀)) :
      z ⟨(S.f d).1.1, (S.f d).2.1⟩ = z ⟨d.1.1, d.2.1⟩ := hz.1 ⟨d.1.1, d.2.1⟩
  have ef (d : G.Dart (part D h₀)) : e D (S.f d).1.1 = d.1.1 := D.edgePair.apply_apply _
  let F : G.Dart (part D h₀) → ZMod 2 := fun d =>
    if S.s d = P then z ⟨d.1.1, d.2.1⟩ else 0
  let T : Finset (G.Dart (part D h₀)) := Finset.univ.filter fun d => d.1.1 < e D d.1.1
  rw [← ZMod.natCast_eq_zero_iff_even]
  calc (((Finset.univ.filter fun i : Chosen G z =>
        S.s i.1 = P ∨ S.s (S.f i.1) = P).card : ℕ) : ZMod 2)
      = ∑ i : Chosen G z, (F i.1 + F (S.f i.1)) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := S.ne i.1
        simp only [F, zf, i.2.2]
        by_cases b1 : S.s i.1 = P <;> by_cases b2 : S.s (S.f i.1) = P <;> simp [b1, b2]
        exact absurd (b1.trans b2.symm) this
    _ = ∑ d ∈ T, (F d + F (S.f d)) := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun d : G.Dart (part D h₀) =>
          d.1.1 < e D d.1.1 ∧ z ⟨d.1.1, d.2.1⟩ = 1) (by simp) (fun d => F d + F (S.f d))]
        refine Finset.sum_subset (fun d hd => ?_) fun d hd hd' => ?_
        · simp only [T, Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
        · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hd hd'
          have z0 : z ⟨d.1.1, d.2.1⟩ = 0 := by
            have := hd' hd; revert this; generalize z ⟨d.1.1, d.2.1⟩ = a; revert a; decide
          simp only [F, zf, z0, ite_self, add_zero]
    _ = ∑ d, F d := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun d : G.Dart (part D h₀) => d.1.1 < e D d.1.1) F]
        congr 1
        refine Finset.sum_nbij' S.f S.f ?_ ?_ (fun d _ => S.f_f d) (fun d _ => S.f_f d)
          (fun d _ => rfl)
        · intro d hd
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ef] at hd ⊢
          exact not_lt.2 hd.le
        · intro d hd
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ef] at hd ⊢
          exact lt_of_le_of_ne (not_lt.1 hd) (D.edgePair.apply_ne d.1.1)
    _ = 0 := sum_from G hz P

/-- The function `π` of an even set: it is constant along paths off `K`, and near the middle of a
side its values on the two sides differ exactly if the edge belongs to the set. -/
theorem colouring {z : part D h₀ → ZMod 2} (hz : (thePart D h₀).Even z) :
    ∃ π : ℝ × ℝ → ZMod 2,
      (∀ p q, JoinedIn (G.edges (part D h₀))ᶜ p q → π p = π q) ∧
      ∀ d : G.Dart (part D h₀), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        π ((G.sides (closed_part h₀)).pt d (1 / 2) +
            t • perp ((G.sides (closed_part h₀)).u d)) +
          π ((G.sides (closed_part h₀)).pt d (1 / 2) +
            t • -perp ((G.sides (closed_part h₀)).u d)) = z ⟨d.1.1, d.2.1⟩ := by
  let _ := Fintype.ofFinite (Chosen G z)
  set S := G.sides (closed_part h₀) with hS
  have zf (d : G.Dart (part D h₀)) :
      z ⟨(S.f d).1.1, (S.f d).2.1⟩ = z ⟨d.1.1, d.2.1⟩ := hz.1 ⟨d.1.1, d.2.1⟩
  have ef (d : G.Dart (part D h₀)) : e D (S.f d).1.1 = d.1.1 := D.edgePair.apply_apply _
  obtain ⟨π, near, path, across⟩ := parity (fun i : Chosen G z => S.ne i.1) (even_ends G hz)
  refine ⟨π, fun p q h => path p q (h.mono ?_), ?_⟩
  · rw [← G.off_eq (closed_part h₀)]
    refine Set.compl_subset_compl.2 (Set.iUnion_subset fun i => ?_)
    exact Set.subset_iUnion S.seg i.1
  have half0 : (0 : ℝ) < 1 / 2 := by norm_num
  have half1 : (1 / 2 : ℝ) < 1 := by norm_num
  have tends (d : G.Dart (part D h₀)) (v : ℝ × ℝ) :
      Tendsto (fun t : ℝ => S.pt d (1 / 2) + t • v) (𝓝[>] 0) (𝓝 (S.pt d (1 / 2))) := by
    have c : Continuous fun t : ℝ => S.pt d (1 / 2) + t • v := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using c.tendsto 0)
  -- a chosen side changes the colour
  have chosen (i : Chosen G z) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      π (S.pt i.1 (1 / 2) + t • perp (S.u i.1)) +
        π (S.pt i.1 (1 / 2) + t • -perp (S.u i.1)) = 1 := by
    obtain ⟨c, hc⟩ := across i (S.pt i.1 (1 / 2)) (by
      rw [openSegment_eq_image']; exact ⟨1 / 2, ⟨half0, half1⟩, rfl⟩) (fun j hj hm => by
        rcases S.eq_of_pt_mem half0 half1 (d := i.1) (c := j.1) hm with E | E
        · exact hj (Subtype.ext E)
        · have := j.2.1
          rw [E, ef] at this
          exact lt_asymm this i.2.1)
    filter_upwards [(tends i.1 _).eventually hc, (tends i.1 _).eventually hc,
      self_mem_nhdsWithin] with t h1 h2 h3
    have pos := mul_pos (Set.mem_Ioi.1 h3) (det_perp_pos (S.u_ne i.1))
    have s1 : side (S.s i.1) (S.s (S.f i.1)) (S.pt i.1 (1 / 2) + t • perp (S.u i.1)) =
        t * det (S.u i.1) (perp (S.u i.1)) := by
      simp [side, det, Sides.pt, Sides.u, perp]; ring
    have s2 : side (S.s i.1) (S.s (S.f i.1)) (S.pt i.1 (1 / 2) + t • -perp (S.u i.1)) =
        -(t * det (S.u i.1) (perp (S.u i.1))) := by
      simp [side, det, Sides.pt, Sides.u, perp]; ring
    rw [h1.1 (by rw [s1]; exact pos), h2.2 (by rw [s2]; linarith), ← add_assoc, self_add, zero_add]
  intro d
  by_cases hd : z ⟨d.1.1, d.2.1⟩ = 1
  · rw [hd]
    rcases lt_or_gt_of_ne (D.edgePair.apply_ne d.1.1) with l | l
    · have := chosen ⟨S.f d, by rw [ef]; exact l, by rw [zf]; exact hd⟩
      have e1 : perp (S.u (S.f d)) = -perp (S.u d) := by rw [S.u_f]; simp [perp]
      simp only [S.pt_f, e1, neg_neg] at this
      norm_num at this ⊢
      filter_upwards [this] with t ht
      rw [add_comm]; exact ht
    · exact chosen ⟨d, l, hd⟩
  · have z0 : z ⟨d.1.1, d.2.1⟩ = 0 := by
      revert hd; generalize z ⟨d.1.1, d.2.1⟩ = a; revert a; decide
    have := near (S.pt d (1 / 2)) fun i hm => by
      rcases S.eq_of_pt_mem half0 half1 (d := d) (c := i.1) hm with E | E
      · exact hd (by rw [← i.2.2]; simp only [E])
      · exact hd (by rw [← zf, ← i.2.2]; simp only [E])
    filter_upwards [(tends d _).eventually this, (tends d _).eventually this] with t h1 h2
    rw [h1, h2, z0, self_add]

theorem face_corners {ρ : ℝ} (hρ : 0 < ρ)
    (near : ∀ h ∈ part D h₀, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
      ∀ a' ∈ Set.Ioo 0 ρ, ∀ b' ∈ Set.Ioo 0 ρ,
        JoinedIn (G.edges (part D h₀))ᶜ (G.corner h a b) (G.corner h a' b'))
    {h h' : Fin (4 * n)} (hh : h ∈ part D h₀) (hh' : h' ∈ part D h₀) (H : D.face h = D.face h')
    {a b a' b' : ℝ} (ha : a ∈ Set.Ioo 0 ρ) (hb : b ∈ Set.Ioo 0 ρ) (ha' : a' ∈ Set.Ioo 0 ρ)
    (hb' : b' ∈ Set.Ioo 0 ρ) :
    JoinedIn (G.edges (part D h₀))ᶜ (G.corner h a b) (G.corner h' a' b') := by
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  obtain ⟨t, h1, h2⟩ := (small.and
    (G.corner_face (closed_part h₀) ⟨h, hh⟩ ⟨h', hh'⟩ H)).exists
  rw [G.off_eq] at h2
  simp only [smul_add] at h2
  exact ((near h hh a ha b hb t h1 t h1).trans h2).trans (near h' hh' t h1 t h1 a' ha' b' hb')

/-- Step 2: the function `f_Z` on the face walks, whose value at a walk is the value of `π` at all
corners of the walk. -/
theorem walk_colouring {ρ : ℝ} (hρ : 0 < ρ)
    (near : ∀ h ∈ part D h₀, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
      ∀ a' ∈ Set.Ioo 0 ρ, ∀ b' ∈ Set.Ioo 0 ρ,
        JoinedIn (G.edges (part D h₀))ᶜ (G.corner h a b) (G.corner h a' b'))
    {z : part D h₀ → ZMod 2} (hz : (thePart D h₀).Even z) :
    ∃ (π : ℝ × ℝ → ZMod 2) (f : walks D (part D h₀) → ZMod 2),
      (∀ p q, JoinedIn (G.edges (part D h₀))ᶜ p q → π p = π q) ∧
      (∀ h, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ, π (G.corner h.1 a b) = f (walk h₀ h)) ∧
      ∀ h, f (walk h₀ h) + f (walk h₀ ((thePart D h₀).r' h)) = z h := by
  obtain ⟨π, path, across⟩ := colouring G hz
  have mid : ρ / 2 ∈ Set.Ioo 0 ρ := ⟨by linarith, by linarith⟩
  choose c hc using walk_surjective (D := D) h₀
  let f : walks D (part D h₀) → ZMod 2 := fun w => π (G.corner (c w).1 (ρ / 2) (ρ / 2))
  have val : ∀ h, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
      π (G.corner h.1 a b) = f (walk h₀ h) := fun h a ha b hb =>
    path _ _ (face_corners G hρ near h.2 (c _).2
      (congrArg Subtype.val (hc (walk h₀ h))).symm ha hb mid mid)
  refine ⟨π, f, path, val, fun h => ?_⟩
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  have h1 := G.corner_left (closed_part h₀) h
  have h2 := G.corner_right (closed_part h₀) ((thePart D h₀).r' h)
  have e1 : (⟨r D ((thePart D h₀).r' h).1, (closed_part h₀).r_mem _ ((thePart D h₀).r' h).2⟩ :
      part D h₀) = h := (thePart D h₀).r_r' h
  rw [e1] at h2
  obtain ⟨t, ht, h3, h4, h5⟩ := (small.and (h1.and (h2.and (across (G.first h))))).exists
  rw [G.off_eq] at h3 h4
  simp only [smul_add] at h3 h4
  rw [← val h t ht t ht, ← val _ t ht t ht]
  unfold Drawing.corner
  rw [path _ _ h3, path _ _ h4]
  exact h5

/-! ### The theorem -/

/-- Certifies `top.knots.code.faces.proof`. Let `K` be the connected part of an end `h₀` in a drawn
code.
(a) `K` has two face walks more than crossings.
(b) For small `a`, `b` the point `corner h a b` lies near the crossing between the ends `h` and
`r h`. Two such points are joined by a path that does not meet `K` exactly if their corners belong
to the same face walk; and each point outside `K` is joined to such points. So the walks correspond
to the components of the complement of `K`.
(c) The corners on the two sides of the edge at `h`, those of `h` and `r⁻¹ h`, belong to different
walks. -/
theorem faces (G : Drawing D) (h₀ : Fin (4 * n)) :
    (walks D (part D h₀)).ncard = (crossings D (part D h₀)).ncard + 2 ∧
    (∃ ρ > 0,
      (∀ h ∈ part D h₀, ∀ h' ∈ part D h₀, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
        ∀ a' ∈ Set.Ioo 0 ρ, ∀ b' ∈ Set.Ioo 0 ρ,
          (JoinedIn (G.edges (part D h₀))ᶜ (G.corner h a b) (G.corner h' a' b') ↔
            D.face h = D.face h')) ∧
      ∀ q ∉ G.edges (part D h₀), ∃ h ∈ part D h₀, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
        JoinedIn (G.edges (part D h₀))ᶜ q (G.corner h a b)) ∧
    ∀ h ∈ part D h₀, D.face h ≠ D.face (D.crossingRotation.symm h) := by
  obtain ⟨ρ, hρ, near⟩ := G.corner_near (closed_part h₀)
  have colours : (thePart D h₀).Colours (walk h₀) := fun z hz => by
    obtain ⟨_, f, _, _, hf⟩ := walk_colouring G hρ near hz
    exact ⟨f, hf⟩
  have base : h₀ ∈ part D h₀ := MulAction.mem_orbit_self h₀
  let _ : Fintype D.Face := Fintype.ofFinite _
  refine ⟨?_, ⟨ρ, hρ, ?_, ?_⟩, ?_⟩
  · have : Nonempty (crossings D (part D h₀)) := ⟨⟨_, h₀, base, rfl⟩⟩
    have := (thePart D h₀).card_walks (walk_step h₀) (walk_surjective h₀) colours
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact this
  · intro h hh h' hh' a ha b hb a' ha' b' hb'
    refine ⟨fun H => ?_, fun H => face_corners G hρ near hh hh' H ha hb ha' hb'⟩
    by_contra hne
    obtain ⟨z, hz, sep⟩ := (thePart D h₀).separate (walk_step h₀) (walk_surjective h₀)
      (u := walk h₀ ⟨h, hh⟩) (v := walk h₀ ⟨h', hh'⟩) fun E => hne (congrArg Subtype.val E)
    obtain ⟨π, f, path, val, hf⟩ := walk_colouring G hρ near hz
    apply sep f hf
    rw [← val ⟨h, hh⟩ a ha b hb, ← val ⟨h', hh'⟩ a' ha' b' hb']
    exact path _ _ H
  · intro q hq
    obtain ⟨h, hh, H⟩ := G.to_corner (closed_part h₀) base hq
    refine ⟨h, hh, fun a ha b hb => ?_⟩
    have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 ρ := Ioo_mem_nhdsGT hρ
    obtain ⟨t, h1, h2⟩ := (small.and H).exists
    exact h2.trans (near h hh t h1 t h1 a ha b hb)
  · intro h hh E
    refine (thePart D h₀).two_sides colours ⟨h, hh⟩ (Subtype.ext ?_)
    have : D.crossingRotation.symm h = r D (r D (r D h)) := by
      rw [Equiv.symm_apply_eq]; exact (r_four D h).symm
    rw [this] at E
    exact E

/-- A code that has a drawing in the plane is planar: the count of (a), added over the connected
parts. -/
theorem isPlanar_of_drawing (G : Drawing D) : D.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq, ← PDCode.card_face]
  let O := D.toPermutationTriple.MonodromyOrbit
  let _ : Fintype O := Fintype.ofFinite _
  let _ : Fintype D.Face := Fintype.ofFinite _
  let mk : Fin (4 * n) → O := fun h => Quotient.mk _ h
  have mk_eq : ∀ h h', mk h = mk h' ↔ h ∈ part D h' := fun h h' =>
    Quotient.eq.trans MulAction.orbitRel_apply
  let α : D.Face → O := fun x => mk (D.face_surjective x).choose
  have hα : ∀ h, α (D.face h) = mk h := fun h =>
    (mk_eq _ _).2 (D.mem_orbit_of_face_eq_face (D.face_surjective (D.face h)).choose_spec.symm)
  let β : Fin n → O := fun i => mk (D.crossing i 0)
  have hβ : ∀ h, β (crossingOf D h) = mk h := fun h => (mk_eq _ _).2 (by
    exact crossing_mem (closed_part h) ⟨_, h, MulAction.mem_orbit_self h, rfl⟩ 0)
  have fibre : ∀ o : O, Fintype.card {x // α x = o} = Fintype.card {i // β i = o} + 2 := fun o => by
    obtain ⟨h₀, rfl⟩ := Quotient.exists_rep o
    change Fintype.card {x // α x = mk h₀} = Fintype.card {i // β i = mk h₀} + 2
    have h1 : {x | α x = mk h₀} = walks D (part D h₀) := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, rfl⟩ := D.face_surjective x
        exact ⟨h, (mk_eq _ _).1 ((hα h).symm.trans hx), rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact (hα h).trans ((mk_eq _ _).2 hh)
    have h2 : {i | β i = mk h₀} = crossings D (part D h₀) := by
      ext i
      constructor
      · intro hi; exact ⟨D.crossing i 0, (mk_eq _ _).1 hi, crossingOf_crossing D i 0⟩
      · rintro ⟨h, hh, rfl⟩; exact (hβ h).trans ((mk_eq _ _).2 hh)
    have := (faces G h₀).1
    rw [← h1, ← h2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact this
  have a1 := Fintype.card_congr (Equiv.sigmaFiberEquiv α)
  have a2 := Fintype.card_congr (Equiv.sigmaFiberEquiv β)
  rw [Fintype.card_sigma] at a1 a2
  rw [Fintype.card_fin] at a2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← a1, Finset.sum_congr rfl
    fun o _ => fibre o, Finset.sum_add_distrib, a2]
  simp [mul_comm, O]

end

end Arche.Lessons.Knots.CodeFaces
