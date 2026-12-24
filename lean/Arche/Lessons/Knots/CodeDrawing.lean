import TauCeti.KnotTheory.PDCode.Planar
import Arche.Lessons.Knots.CodeSides

/-! Drawings of a code in the plane, and the face walks drawn beside the edges. The definition
`Drawing` says when a code comes from a polygonal diagram. `corner_walk` draws one step of a face
walk as a path that does not meet the edges. -/
namespace Arche.Lessons.Knots.CodeDrawing

open Filter Topology TauCeti CodeSides

noncomputable section

variable {n : ℕ}

/-- The crossing at which the end `h` lies. -/
def crossingOf (D : PDCode n) (h : Fin (4 * n)) : Fin n :=
  ((PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

/-- The other end of the same edge: the map `e` of the code. -/
abbrev e (D : PDCode n) (h : Fin (4 * n)) : Fin (4 * n) := D.edgePair.val h

/-- The next end counterclockwise at the same crossing: the map `r` of the code. -/
abbrev r (D : PDCode n) (h : Fin (4 * n)) : Fin (4 * n) := D.crossingRotation h

/-- A drawing of a code in the plane by polygons. The edge with the end `h` is a polygon with the
`len h` sides `pt h k — pt h (k + 1)` for `k < len h`, read from `h` to `e h`. (Free circles do not
belong to the edges and are left out.) -/
structure Drawing (D : PDCode n) where
  /-- The place of each crossing. -/
  pos : Fin n → ℝ × ℝ
  /-- The number of sides of the polygon that begins at an end. -/
  len : Fin (4 * n) → ℕ
  /-- The vertices of this polygon: the crossing at `h`, then the bends, then the crossing at
  `e h`. -/
  pt : Fin (4 * n) → ℕ → ℝ × ℝ
  /-- Different crossings have different places. -/
  pos_injective : Function.Injective pos
  len_pos : ∀ h, 0 < len h
  /-- The polygon of `h` begins at the crossing of `h`. -/
  pt_zero : ∀ h, pt h 0 = pos (crossingOf D h)
  /-- The polygon of `e h` is that of `h` in the reverse order. -/
  len_e : ∀ h, len (e D h) = len h
  pt_e : ∀ h k, k ≤ len h → pt (e D h) k = pt h (len h - k)
  /-- Sides have positive length. -/
  pt_ne : ∀ h k, k < len h → pt h k ≠ pt h (k + 1)
  /-- A common point of two different sides (the second one is neither the first one nor the first
  one read backwards) is an end of the first one, and so by symmetry of both. -/
  meet : ∀ h k h' k', k < len h → k' < len h' →
    ¬ (h' = h ∧ k' = k) → ¬ (h' = e D h ∧ k' = len h - 1 - k) →
    ∀ p ∈ segment ℝ (pt h k) (pt h (k + 1)), p ∈ segment ℝ (pt h' k') (pt h' (k' + 1)) →
      p = pt h k ∨ p = pt h (k + 1)
  /-- Two different sides begin at the same point only if both begin at the same crossing, or if
  they are the two sides at a bend, read away from it. -/
  start : ∀ h k h' k', k < len h → k' < len h' → pt h k = pt h' k' →
    (h' = h ∧ k' = k) ∨ (k = 0 ∧ k' = 0 ∧ crossingOf D h' = crossingOf D h) ∨
      (0 < k ∧ h' = e D h ∧ k' = len h - k)
  /-- At a crossing the first sides of opposite ends have opposite directions. -/
  straight : ∀ h, ∃ c : ℝ, 0 < c ∧
    pt (r D (r D h)) 1 - pt (r D (r D h)) 0 = -(c • (pt h 1 - pt h 0))
  /-- The end `r h` follows `h` counterclockwise, at an angle less than two right angles. -/
  turn : ∀ h, 0 < det (pt h 1 - pt h 0) (pt (r D h) 1 - pt (r D h) 0)

theorem crossingOf_crossing (D : PDCode n) (i : Fin n) (k : Fin 4) :
    crossingOf D (D.crossing i k) = i := by simp [crossingOf]

theorem r_crossing (D : PDCode n) (i : Fin n) (k : Fin 4) :
    r D (D.crossing i k) = D.crossing i (k + 1) := by
  rw [r, PDCode.crossing_apply, PDCode.crossingRotation_crossing]

theorem exists_crossing (D : PDCode n) (h : Fin (4 * n)) :
    ∃ k, h = D.crossing (crossingOf D h) k :=
  ⟨((PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)).2, by simp [crossingOf]⟩

theorem crossingOf_r (D : PDCode n) (h : Fin (4 * n)) : crossingOf D (r D h) = crossingOf D h := by
  obtain ⟨k, hk⟩ := exists_crossing D h
  rw [hk, r_crossing]; simp only [crossingOf_crossing]

/-- The ends at the crossing of `h` are `h`, `r h`, `r (r h)`, `r (r (r h))`. -/
theorem same_crossing (D : PDCode n) {h h' : Fin (4 * n)} (H : crossingOf D h' = crossingOf D h) :
    h' = h ∨ h' = r D h ∨ h' = r D (r D h) ∨ h' = r D (r D (r D h)) := by
  obtain ⟨k, hk⟩ := exists_crossing D h
  obtain ⟨k', hk'⟩ := exists_crossing D h'
  rw [H] at hk'
  generalize crossingOf D h = i at hk hk'
  subst hk hk'
  simp only [r_crossing]
  have : k' = k ∨ k' = k + 1 ∨ k' = k + 1 + 1 ∨ k' = k + 1 + 1 + 1 := by
    clear H; revert k k'; decide
  rcases this with rfl | rfl | rfl | rfl <;> simp

theorem r_four (D : PDCode n) (h : Fin (4 * n)) : r D (r D (r D (r D h))) = h := by
  obtain ⟨k, hk⟩ := exists_crossing D h
  rw [hk]; simp only [r_crossing]
  have : k + 1 + 1 + 1 + 1 = k := by clear hk; revert k; decide
  rw [this]

/-- A set of ends closed under the two maps of the code, such as a connected part. -/
structure Closed (D : PDCode n) (K : Set (Fin (4 * n))) : Prop where
  e_mem : ∀ h ∈ K, e D h ∈ K
  r_mem : ∀ h ∈ K, r D h ∈ K

namespace Drawing

variable {D : PDCode n} (G : Drawing D) (K : Set (Fin (4 * n)))

/-- The union of the edges with ends in `K`, as a set of points in the plane. -/
def edges : Set (ℝ × ℝ) :=
  {p | ∃ h ∈ K, ∃ k < G.len h, p ∈ segment ℝ (G.pt h k) (G.pt h (k + 1))}

/-- The direction in which the edge leaves the crossing at the end `h`. -/
def dir (h : Fin (4 * n)) : ℝ × ℝ := G.pt h 1 - G.pt h 0

/-- A point in the corner of `h`, that is between the ends `h` and `r h`. For small positive `a`, `b`
these are the points close to the crossing in this corner. -/
def corner (h : Fin (4 * n)) (a b : ℝ) : ℝ × ℝ :=
  G.pos (crossingOf D h) + (a • G.dir h + b • G.dir (r D h))

/-- The sides of the edges in `K`, read from both ends. -/
abbrev Dart := {x : Fin (4 * n) × ℕ // x.1 ∈ K ∧ x.2 < G.len x.1}

instance : Finite (G.Dart K) := by
  have : {x : Fin (4 * n) × ℕ | x.1 ∈ K ∧ x.2 < G.len x.1}.Finite := by
    refine (Set.finite_iUnion fun h : Fin (4 * n) =>
      ((Set.finite_Iio (G.len h)).image fun k => (h, k))).subset ?_
    rintro ⟨h, k⟩ ⟨-, hk⟩
    exact Set.mem_iUnion.2 ⟨h, k, hk, rfl⟩
  exact this

variable {K} (hK : Closed D K)

/-- The same side read from the other end. -/
def flip (d : G.Dart K) : G.Dart K :=
  ⟨(e D d.1.1, G.len d.1.1 - 1 - d.1.2), hK.e_mem _ d.2.1, by
    have := d.2.2; simp only [G.len_e]; omega⟩

theorem flip_flip (d : G.Dart K) : G.flip hK (G.flip hK d) = d := by
  obtain ⟨⟨h, k⟩, hh, hk⟩ := d
  apply Subtype.ext
  simp only [flip, G.len_e, e, PerfectMatching.apply_apply, Prod.mk.injEq, true_and]
  simp only at hk
  omega

theorem pt_flip (d : G.Dart K) :
    G.pt (G.flip hK d).1.1 (G.flip hK d).1.2 = G.pt d.1.1 (d.1.2 + 1) := by
  obtain ⟨⟨h, k⟩, hh, hk⟩ := d
  simp only at hk
  simp only [flip]
  rw [G.pt_e h _ (by omega)]
  congr 1; omega

/-- The sides of the edges in `K` as a system of sides. -/
def sides : Sides (G.Dart K) where
  s d := G.pt d.1.1 d.1.2
  f := G.flip hK
  f_f := G.flip_flip hK
  ne d := by rw [pt_flip]; exact G.pt_ne _ _ d.2.2
  meet d d' h1 h2 p hp hp' := by
    simp only [pt_flip] at *
    refine G.meet _ _ _ _ d.2.2 d'.2.2 (fun h => h1 ?_) (fun h => h2 ?_) p hp hp'
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · exact Subtype.ext (Prod.ext h.1 h.2)

theorem sides_s (d : G.Dart K) : (G.sides hK).s d = G.pt d.1.1 d.1.2 := rfl
theorem sides_f (d : G.Dart K) : (G.sides hK).f d = G.flip hK d := rfl

theorem off_eq : (G.sides hK).off = (G.edges K)ᶜ := by
  unfold Sides.off
  congr 1
  ext p
  simp only [Set.mem_iUnion, Sides.seg, sides_f, sides_s, pt_flip]
  constructor
  · rintro ⟨d, hd⟩; exact ⟨d.1.1, d.2.1, d.1.2, d.2.2, hd⟩
  · rintro ⟨h, hh, k, hk, hp⟩; exact ⟨⟨(h, k), hh, hk⟩, hp⟩

/-- The first side at the end `h`. -/
def first (h : K) : G.Dart K := ⟨(h.1, 0), h.2, G.len_pos _⟩

theorem u_first (h : K) : (G.sides hK).u (G.first h) = G.dir h := by
  simp only [Sides.u, sides_f, sides_s, pt_flip]; rfl

theorem s_first (h : K) : (G.sides hK).s (G.first h) = G.pos (crossingOf D h) := G.pt_zero _

/-- Beside the middle of a side, on its left. -/
def LeftOf (d : G.Dart K) (p v : ℝ × ℝ) : Prop :=
  (G.sides hK).Conn p v ((G.sides hK).pt d (1 / 2)) (perp ((G.sides hK).u d))

/-- Beside the middle of a side, on its right. -/
def RightOf (d : G.Dart K) (p v : ℝ × ℝ) : Prop :=
  (G.sides hK).Conn p v ((G.sides hK).pt d (1 / 2)) (-perp ((G.sides hK).u d))

theorem rightOf_iff (d : G.Dart K) (p v : ℝ × ℝ) :
    G.RightOf hK d p v ↔ G.LeftOf hK (G.flip hK d) p v := by
  unfold RightOf LeftOf
  rw [← sides_f, Sides.pt_f, Sides.u_f]
  have : perp (-(G.sides hK).u d) = -perp ((G.sides hK).u d) := by simp [perp]
  rw [this, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- At a bend a walk goes on, on the same side of the edge. -/
theorem left_step {h : Fin (4 * n)} (hh : h ∈ K) {k : ℕ} (hk : k + 1 < G.len h) {p v : ℝ × ℝ}
    (H : G.LeftOf hK ⟨(h, k + 1), hh, hk⟩ p v) :
    G.LeftOf hK ⟨(h, k), hh, by simp only; omega⟩ p v := by
  let d : G.Dart K := ⟨(h, k + 1), hh, hk⟩
  let d' : G.Dart K := ⟨(e D h, G.len h - (k + 1)), hK.e_mem _ hh, by simp only [G.len_e]; omega⟩
  have hs : (G.sides hK).s d' = (G.sides hK).s d := by
    simp only [sides_s, d, d']
    rw [G.pt_e h _ (by omega)]; congr 1; omega
  have hdd : d' ≠ d := fun E => D.edgePair.apply_ne h (congrArg (fun x : G.Dart K => x.1.1) E)
  have := (G.sides hK).bend hs hdd fun c hc => by
    rcases G.start h (k + 1) c.1.1 c.1.2 hk c.2.2 hc.symm with E | E | E
    · exact Or.inl (Subtype.ext (Prod.ext E.1 E.2))
    · omega
    · exact Or.inr (Subtype.ext (Prod.ext E.2.1 E.2.2))
  have h1 : G.RightOf hK d' p v := Sides.Conn.trans H this
  rw [rightOf_iff] at h1
  convert h1 using 1
  apply Subtype.ext
  simp only [flip, d', G.len_e, e, PerfectMatching.apply_apply, Prod.mk.injEq, true_and]
  omega

theorem left_first {h : Fin (4 * n)} (hh : h ∈ K) {p v : ℝ × ℝ} : ∀ (k : ℕ) (hk : k < G.len h),
    G.LeftOf hK ⟨(h, k), hh, hk⟩ p v → G.LeftOf hK (G.first ⟨h, hh⟩) p v
  | 0, _, H => H
  | k + 1, hk, H => left_first hh k (by omega) (G.left_step hK hh hk H)

/-- Between `h` and `r h` no edge leaves the crossing. -/
theorem empty_corner (h : K) :
    (G.sides hK).Empty (G.first h) (G.first ⟨r D h, hK.r_mem _ h.2⟩) := by
  have self (z : ℝ × ℝ) : det z z = 0 := by simp [det]; ring
  have neg (z z' : ℝ × ℝ) (c : ℝ) : det z (-(c • z')) = -(c * det z z') := by simp [det]; ring
  intro c hc
  rcases G.start h 0 c.1.1 c.1.2 (G.len_pos _) c.2.2 hc.symm with E | E | E
  · obtain rfl : c = G.first h := Subtype.ext (Prod.ext E.1 E.2)
    simp [self]
  · have hu : (G.sides hK).u c = G.dir c.1.1 := by
      rw [show c = G.first ⟨c.1.1, c.2.1⟩ from Subtype.ext (Prod.ext rfl E.2.1), u_first]
      rfl
    rw [hu, u_first, u_first]
    rcases same_crossing D E.2.2 with E' | E' | E' | E' <;> rw [E']
    · simp [self]
    · simp [self]
    · obtain ⟨c, hc, e'⟩ := G.straight h
      rw [show G.dir (r D (r D h)) = -(c • G.dir h) from e', neg, self]; simp
    · obtain ⟨c, hc, e'⟩ := G.straight (r D h)
      rw [show G.dir (r D (r D (r D h))) = -(c • G.dir (r D h)) from e', neg]
      have := mul_pos hc (G.turn h)
      intro h'; exact absurd h'.1 (not_lt.2 (by unfold dir at *; linarith))
  · exact absurd E.1 (lt_irrefl 0)

/-- The corner of `h` lies on the left of the edge of `h`. -/
theorem corner_left (h : K) : G.LeftOf hK (G.first h) (G.pos (crossingOf D h))
    (G.dir h + G.dir (r D h)) := by
  have := (G.sides hK).corner_left (by simp only [u_first]; exact G.turn h) (G.empty_corner hK h)
  rw [s_first, u_first, u_first] at this
  unfold LeftOf; rw [u_first]; exact this

/-- The corner of `h` lies on the right of the edge of `r h`. -/
theorem corner_right (h : K) : G.RightOf hK (G.first ⟨r D h, hK.r_mem _ h.2⟩)
    (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h)) := by
  have := (G.sides hK).corner_right (by rw [s_first, s_first]; simp only [crossingOf_r])
    (by simp only [u_first]; exact G.turn h) (G.empty_corner hK h)
  rw [s_first, u_first, u_first] at this
  unfold RightOf; rw [u_first]; exact this

/-- One step of a face walk drawn beside the edge of `r h`, from the corner of `h` to that of
`w h = e (r h)`. -/
theorem corner_walk (h : K) : (G.sides hK).Conn
    (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h))
    (G.pos (crossingOf D (D.facePerm h)))
    (G.dir (D.facePerm h) + G.dir (r D (D.facePerm h))) := by
  have hw : D.facePerm h ∈ K := by
    rw [PDCode.facePerm_apply]; exact hK.e_mem _ (hK.r_mem _ h.2)
  have h1 := (G.rightOf_iff hK _ _ _).1 (G.corner_right hK h)
  exact Sides.Conn.trans (G.left_first hK hw _ (by
    rw [PDCode.facePerm_apply]; change _ < G.len (e D (r D h))
    rw [G.len_e]; have := G.len_pos (r D h); simp only [first]; omega) h1) (G.corner_left hK ⟨_, hw⟩).symm

/-- Corners of the same face walk are joined beside the edges. -/
theorem corner_face (h h' : K) (H : D.face h = D.face h') : (G.sides hK).Conn
    (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h))
    (G.pos (crossingOf D h')) (G.dir h' + G.dir (r D h')) := by
  obtain ⟨i, -, hi⟩ := (D.face_eq_face_iff.1 H).exists_pow_eq'
  have self : (G.sides hK).Conn (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h))
      (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h)) :=
    (G.corner_walk hK h).trans (G.corner_walk hK h).symm
  have key : ∀ i : ℕ, (D.facePerm ^ i) h ∈ K ∧ (G.sides hK).Conn
      (G.pos (crossingOf D h)) (G.dir h + G.dir (r D h))
      (G.pos (crossingOf D ((D.facePerm ^ i) h)))
      (G.dir ((D.facePerm ^ i) h) + G.dir (r D ((D.facePerm ^ i) h))) := by
    intro i
    induction i with
    | zero => exact ⟨h.2, self⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨?_, ih.2.trans (G.corner_walk hK ⟨_, ih.1⟩)⟩
      rw [PDCode.facePerm_apply]; exact hK.e_mem _ (hK.r_mem _ ih.1)
  rw [← hi]; exact (key i).2

include hK in
/-- All points of one corner that are close enough to the crossing are joined. -/
theorem corner_near : ∃ ρ > 0, ∀ h ∈ K, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
    ∀ a' ∈ Set.Ioo 0 ρ, ∀ b' ∈ Set.Ioo 0 ρ,
      JoinedIn (G.edges K)ᶜ (G.corner h a b) (G.corner h a' b') := by
  have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ h : K, ∀ a ∈ Set.Ioo 0 ρ, ∀ b ∈ Set.Ioo 0 ρ,
      ∀ a' ∈ Set.Ioo 0 ρ, ∀ b' ∈ Set.Ioo 0 ρ,
        JoinedIn (G.edges K)ᶜ (G.corner h a b) (G.corner h a' b') := by
    refine eventually_all.2 fun h => ?_
    obtain ⟨ρ, hρ, H⟩ := (G.sides hK).joined_of_clear (Sides.convex_sector _ _)
      ((G.sides hK).clear_sector (G.empty_corner hK h))
    simp only [u_first, s_first, off_eq] at H
    have c : Continuous fun t : ℝ => t * (‖G.dir h‖ + ‖G.dir (r D h)‖) := by fun_prop
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((c.tendsto 0).eventually_lt_const (show _ < ρ by simpa using hρ))] with t ht
    have small : ∀ a ∈ Set.Ioo 0 t, ∀ b ∈ Set.Ioo 0 t,
        ‖a • G.dir h + b • G.dir (r D h)‖ < ρ := fun a ha b hb => by
      refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ ht)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1.le, Real.norm_of_nonneg hb.1.le, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right ha.2.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb.2.le (norm_nonneg _))
    intro a ha b hb a' ha' b' hb'
    exact H _ (Sides.combo_mem_sector (G.turn h) ha.1 hb.1) _ (Sides.combo_mem_sector (G.turn h) ha'.1 hb'.1)
      (small a ha b hb) (small a' ha' b' hb')
  obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ρ, h2, fun h hh => h1 ⟨h, hh⟩⟩

include hK in
/-- Each point off `K` is joined to a point beside a side, and along this edge to a corner. -/
theorem to_corner {h₀ : Fin (4 * n)} (h0 : h₀ ∈ K) {q : ℝ × ℝ} (hq : q ∉ G.edges K) :
    ∃ h ∈ K, ∀ᶠ t in 𝓝[>] (0 : ℝ), JoinedIn (G.edges K)ᶜ q (G.corner h t t) := by
  have hq' : q ∈ (G.sides hK).off := by rw [off_eq]; exact hq
  -- `q` does not lie on the lines of both strands at a crossing
  obtain ⟨d, hd⟩ : ∃ d, det ((G.sides hK).u d) (q - (G.sides hK).s d) ≠ 0 := by
    by_contra H
    push Not at H
    have h1 := H (G.first ⟨h₀, h0⟩)
    have h2 := H (G.first ⟨r D h₀, hK.r_mem _ h0⟩)
    have h3 := G.turn h₀
    rw [u_first, s_first] at h1 h2
    simp only [crossingOf_r] at h2
    change 0 < det (G.dir h₀) (G.dir (r D h₀)) at h3
    simp only [det, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
    have x : (q.1 - (G.pos (crossingOf D h₀)).1) *
        ((G.dir h₀).1 * (G.dir (r D h₀)).2 - (G.dir h₀).2 * (G.dir (r D h₀)).1) = 0 := by
      linear_combination (G.dir (r D h₀)).1 * h1 - (G.dir h₀).1 * h2
    have y : (q.2 - (G.pos (crossingOf D h₀)).2) *
        ((G.dir h₀).1 * (G.dir (r D h₀)).2 - (G.dir h₀).2 * (G.dir (r D h₀)).1) = 0 := by
      linear_combination (G.dir (r D h₀)).2 * h1 - (G.dir h₀).2 * h2
    have x' := (mul_eq_zero.1 x).resolve_right h3.ne'
    have y' := (mul_eq_zero.1 y).resolve_right h3.ne'
    have : q = G.pt h₀ 0 := by
      rw [G.pt_zero]; exact Prod.ext (by linarith) (by linarith)
    exact hq ⟨h₀, h0, 0, G.len_pos _, this ▸ left_mem_segment ℝ _ _⟩
  obtain ⟨c, hc⟩ := (G.sides hK).reach hq' hd
  have self : G.LeftOf hK c ((G.sides hK).pt c (1 / 2)) (perp ((G.sides hK).u c)) :=
    (G.sides hK).slide c (by norm_num) (by norm_num)
  have h1 := G.left_first hK c.2.1 c.1.2 c.2.2 self
  have h2 := h1.trans (G.corner_left hK ⟨_, c.2.1⟩).symm
  refine ⟨c.1.1, c.2.1, ?_⟩
  filter_upwards [hc, h2] with t h3 h4
  rw [← off_eq G hK]
  have := h3.trans h4
  simpa only [corner, smul_add] using this

end Drawing

end

end Arche.Lessons.Knots.CodeDrawing
