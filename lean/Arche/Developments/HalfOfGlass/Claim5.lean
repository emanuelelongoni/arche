import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.projective.moulton.half-of-glass`, stated in the section
"A figure that knows one sum".

The projective plane over a division ring `K` is given by its points `Pt K`, the subspaces of
dimension 1 of `K^3`, and its lines `Ln K`, the subspaces of dimension 2. Scalars stand on the left.
A plane is used only through the relation "the point `p` lies on the line `l`", so that `Col`,
`Quad` and `Diagonal` make sense for every relation between points and lines.
-/

namespace Arche.Developments.HalfOfGlass.Claim5

open Module Projectivization
open scoped LinearAlgebra.Projectivization Matrix

section Incidence
variable {P L : Type*} (I : P → L → Prop)

/-- Some line contains `a`, `b` and `c`. If `a` and `b` are different points of a plane, this says
that `c` lies on the line `ab`. -/
def Col (a b c : P) : Prop := ∃ l, I a l ∧ I b l ∧ I c l

/-- Four points, no three on a line. -/
def Quad (a b c d : P) : Prop := ¬ Col I a b c ∧ ¬ Col I a b d ∧ ¬ Col I a c d ∧ ¬ Col I b c d

/-- `p` lies on `ab` and `cd`, `q` on `ac` and `bd`, `r` on `ad` and `bc`. -/
def Diagonal (a b c d p q r : P) : Prop :=
  (Col I a b p ∧ Col I c d p) ∧ (Col I a c q ∧ Col I b d q) ∧ (Col I a d r ∧ Col I b c r)

end Incidence

/-- The points of the projective plane over `K`. -/
abbrev Pt (K : Type*) [DivisionRing K] := ℙ K (Fin 3 → K)

/-- The lines of the projective plane over `K`. -/
abbrev Ln (K : Type*) [DivisionRing K] := {U : Submodule K (Fin 3 → K) // finrank K U = 2}

/-- The point `p` lies on the line `l`. -/
def On {K : Type*} [DivisionRing K] (p : Pt K) (l : Ln K) : Prop := p.submodule ≤ l.1

section Vectors
variable {K : Type*} [DivisionRing K]

/-- `p = K w`: the vector `w` is not `0` and belongs to the point `p`. -/
def IsPt (p : Pt K) (w : Fin 3 → K) : Prop := ∃ h : w ≠ 0, p = mk K w h

theorem IsPt.exists (p : Pt K) : ∃ w, IsPt p w := ⟨p.rep, p.rep_ne_zero, p.mk_rep.symm⟩

theorem isPt_mk {w : Fin 3 → K} (h : w ≠ 0) : IsPt (mk K w h) w := ⟨h, rfl⟩

theorem IsPt.on_iff {p : Pt K} {w : Fin 3 → K} (h : IsPt p w) (l : Ln K) : On p l ↔ w ∈ l.1 := by
  obtain ⟨h0, rfl⟩ := h
  rw [On, submodule_mk, Submodule.span_singleton_le_iff_mem]

theorem IsPt.eq {p q : Pt K} {w : Fin 3 → K} (h : IsPt p w) (h' : IsPt q w) : p = q := by
  obtain ⟨h0, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem IsPt.smul {p : Pt K} {w : Fin 3 → K} (h : IsPt p w) {c : K} (hc : c ≠ 0) :
    IsPt p (c • w) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨smul_ne_zero hc h0, ((mk_eq_mk_iff' K _ _ _ _).2 ⟨c, rfl⟩).symm⟩

theorem IsPt.of_smul {p : Pt K} {c : K} {w : Fin 3 → K} (h : IsPt p (c • w)) : IsPt p w := by
  have hc : c ≠ 0 := fun h0 => h.1 (by rw [h0, zero_smul])
  simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc)

/-- Vectors of two different points are linearly independent. -/
theorem IsPt.indep {p q : Pt K} {v w : Fin 3 → K} (h : IsPt p v) (h' : IsPt q w) (hpq : p ≠ q)
    {s t : K} (e : s • v + t • w = 0) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    by_contra hs
    have e1 : s • v = (-t) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
    have ht : -t ≠ 0 := fun h0 => smul_ne_zero hs h.1 (by rw [e1, h0, zero_smul])
    exact hpq ((h.smul hs).eq (e1 ▸ h'.smul ht))
  subst hs
  rw [zero_smul, zero_add] at e
  exact ⟨rfl, (smul_eq_zero.1 e).resolve_right h'.1⟩

theorem finrank_pair {p q : Pt K} {v w : Fin 3 → K} (h : IsPt p v) (h' : IsPt q w) (hpq : p ≠ q) :
    finrank K (Submodule.span K {v, w}) = 2 := by
  have h1 := finrank_span_eq_card (LinearIndependent.pair_iff.2 fun s t e => h.indep h' hpq e)
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h1

/-- The points of the line through `K v` and `K w` belong to the combinations of `v` and `w`. -/
theorem on_line_iff {p q x : Pt K} {v w u : Fin 3 → K} (h : IsPt p v) (h' : IsPt q w)
    (hx : IsPt x u) (hpq : p ≠ q) {l : Ln K} (hp : On p l) (hq : On q l) :
    On x l ↔ ∃ s t : K, s • v + t • w = u := by
  have : FiniteDimensional K l.1 := FiniteDimensional.of_finrank_pos (by rw [l.2]; omega)
  have e : Submodule.span K {v, w} = l.1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_pair h h' hpq, l.2])
    rw [Submodule.span_le]
    rintro y (rfl | rfl)
    exacts [(h.on_iff l).1 hp, (h'.on_iff l).1 hq]
  rw [hx.on_iff, ← e, Submodule.mem_span_pair]

/-- Any two points lie on a line. -/
theorem exists_line (p q : Pt K) : ∃ l : Ln K, On p l ∧ On q l := by
  have key : ∀ p q : Pt K, p ≠ q → ∃ l : Ln K, On p l ∧ On q l := by
    intro p q hpq
    obtain ⟨v, hv⟩ := IsPt.exists p
    obtain ⟨w, hw⟩ := IsPt.exists q
    exact ⟨⟨_, finrank_pair hv hw hpq⟩, (hv.on_iff _).2 (Submodule.subset_span (by simp)),
      (hw.on_iff _).2 (Submodule.subset_span (by simp))⟩
  by_cases hpq : p = q
  · subst hpq
    have h1 : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h2 : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have h3 : mk K _ h1 ≠ mk K _ h2 := by
      intro h
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
      simpa using congrFun hc 0
    by_cases h4 : p = mk K _ h1
    · obtain ⟨l, hl, -⟩ := key p (mk K _ h2) (h4 ▸ h3)
      exact ⟨l, hl, hl⟩
    · obtain ⟨l, hl, -⟩ := key p _ h4
      exact ⟨l, hl, hl⟩
  · exact key p q hpq

/-- `z` lies on the line through `x` and `y`, in vectors. -/
theorem col_iff {p q x : Pt K} {v w u : Fin 3 → K} (h : IsPt p v) (h' : IsPt q w)
    (hx : IsPt x u) (hpq : p ≠ q) : Col On p q x ↔ ∃ s t : K, s • v + t • w = u := by
  constructor
  · rintro ⟨l, hp, hq, hl⟩
    exact (on_line_iff h h' hx hpq hp hq).1 hl
  · intro e
    obtain ⟨l, hp, hq⟩ := exists_line p q
    exact ⟨l, hp, hq, (on_line_iff h h' hx hpq hp hq).2 e⟩

theorem ne_of_not_col {a b c : Pt K} (h : ¬ Col On a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h
  · obtain ⟨l, h1, h2⟩ := exists_line a c
    exact ⟨l, h1, h1, h2⟩
  · obtain ⟨l, h1, h2⟩ := exists_line a b
    exact ⟨l, h1, h2, h1⟩
  · obtain ⟨l, h1, h2⟩ := exists_line a b
    exact ⟨l, h1, h2, h2⟩

/-- Three points that are not on a line have linearly independent vectors. -/
def Indep (u v w : Fin 3 → K) : Prop :=
  ∀ x y z : K, x • u + y • v + z • w = 0 → x = 0 ∧ y = 0 ∧ z = 0

theorem not_col_iff {a b c : Pt K} {u v w : Fin 3 → K} (ha : IsPt a u) (hb : IsPt b v)
    (hc : IsPt c w) : ¬ Col On a b c ↔ Indep u v w := by
  constructor
  · intro h x y z e
    have hab := (ne_of_not_col h).1
    have hz : z = 0 := by
      by_contra hz
      apply h
      rw [col_iff ha hb (hc.smul hz) hab]
      refine ⟨-x, -y, ?_⟩
      rw [neg_smul, neg_smul, ← sub_eq_zero, ← neg_eq_zero, ← e]
      abel
    subst hz
    rw [zero_smul, add_zero] at e
    obtain ⟨h1, h2⟩ := ha.indep hb hab e
    exact ⟨h1, h2, rfl⟩
  · intro h hcol
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨h0, e0⟩ := ha
      obtain ⟨h1, e1⟩ := hb
      obtain ⟨k, hk⟩ := (mk_eq_mk_iff' K _ _ _ _).1 (e0.symm.trans e1)
      have := (h 1 (-k) 0 (by rw [neg_smul, hk, one_smul, zero_smul]; abel)).1
      exact one_ne_zero this
    obtain ⟨s, t, e⟩ := (col_iff ha hb hc hab).1 hcol
    have := (h s t (-1) (by rw [neg_smul, one_smul, e]; abel)).2.2
    exact one_ne_zero (neg_eq_zero.1 this)

/-- Three linearly independent vectors span `K^3`. -/
theorem Indep.span {u v w : Fin 3 → K} (h : Indep u v w) (x : Fin 3 → K) :
    ∃ r s t : K, r • u + s • v + t • w = x := by
  have hli : LinearIndependent K ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨h0, h1, h2⟩ := h _ _ _ hg
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  have h1 := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have h2 : x ∈ Submodule.span K (Set.range ![u, v, w]) := by rw [h1]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h2
  exact ⟨g 0, g 1, g 2, by rw [← hg, Fin.sum_univ_three]; rfl⟩

/-- Four points, no three on a line, are `K u`, `K v`, `K w` and `K (u + v + w)`. -/
theorem exists_frame {a b c d : Pt K} (h : Quad On a b c d) :
    ∃ u v w, Indep u v w ∧ IsPt a u ∧ IsPt b v ∧ IsPt c w ∧ IsPt d (u + v + w) := by
  obtain ⟨u, hu⟩ := IsPt.exists a
  obtain ⟨v, hv⟩ := IsPt.exists b
  obtain ⟨w, hw⟩ := IsPt.exists c
  obtain ⟨x, hx⟩ := IsPt.exists d
  obtain ⟨habc, habd, hacd, hbcd⟩ := h
  have hi := (not_col_iff hu hv hw).1 habc
  obtain ⟨r, s, t, rfl⟩ := hi.span x
  obtain ⟨hab, hac, hbc⟩ := ne_of_not_col habc
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbcd ((col_iff hv hw hx hbc).2 ⟨s, t, by rw [zero_smul, zero_add]⟩)
  have hs : s ≠ 0 := by
    rintro rfl
    exact hacd ((col_iff hu hw hx hac).2 ⟨r, t, by rw [zero_smul, add_zero]⟩)
  have ht : t ≠ 0 := by
    rintro rfl
    exact habd ((col_iff hu hv hx hab).2 ⟨r, s, by rw [zero_smul, add_zero]⟩)
  have h1 := hu.smul hr
  have h2 := hv.smul hs
  have h3 := hw.smul ht
  exact ⟨_, _, _, (not_col_iff h1 h2 h3).1 habc, h1, h2, h3, hx⟩

theorem Indep.swap {u v w : Fin 3 → K} (h : Indep u v w) : Indep u w v := fun x y z e => by
  obtain ⟨h1, h2, h3⟩ := h x z y (by rw [← e]; abel)
  exact ⟨h1, h3, h2⟩

theorem Indep.rot {u v w : Fin 3 → K} (h : Indep u v w) : Indep v w u := fun x y z e => by
  obtain ⟨h1, h2, h3⟩ := h z x y (by rw [← e]; abel)
  exact ⟨h2, h3, h1⟩

/-- The lines through `K u`, `K v` and through `K w`, `K (u + v + w)` meet in `K (u + v)`. -/
theorem meet_iff {a b c d p : Pt K} {u v w : Fin 3 → K} (h : Indep u v w) (ha : IsPt a u)
    (hb : IsPt b v) (hc : IsPt c w) (hd : IsPt d (u + v + w)) :
    (Col On a b p ∧ Col On c d p) ↔ IsPt p (u + v) := by
  have hab := (ne_of_not_col ((not_col_iff ha hb hc).2 h)).1
  have hcd : c ≠ d := by
    refine (ne_of_not_col (c := a) ((not_col_iff hc hd ha).2 fun x y z e => ?_)).1
    obtain ⟨h1, h2, h3⟩ := h (y + z) y (x + y) (by
      rw [← e]; simp only [add_smul, smul_add]; abel)
    subst h2
    exact ⟨by simpa using h3, rfl, by simpa using h1⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := IsPt.exists p
    obtain ⟨s, t, e⟩ := (col_iff ha hb hx hab).1 h1
    obtain ⟨r, k, e'⟩ := (col_iff hc hd hx hcd).1 h2
    obtain ⟨h3, h4, -⟩ := h (s - k) (t - k) (-(r + k)) (by
      rw [← sub_eq_zero.2 (e.trans e'.symm)]
      simp only [add_smul, sub_smul, smul_add, neg_smul]; abel)
    rw [sub_eq_zero] at h3 h4
    subst h3
    subst h4
    rw [← smul_add] at e
    exact (e ▸ hx).of_smul
  · intro hx
    refine ⟨(col_iff ha hb hx hab).2 ⟨1, 1, by simp⟩, (col_iff hc hd hx hcd).2 ⟨-1, 1, ?_⟩⟩
    rw [neg_smul, one_smul, one_smul]
    abel

/-- The three diagonal points in vectors. -/
theorem diagonal_iff {a b c d p q r : Pt K} {u v w : Fin 3 → K} (h : Indep u v w) (ha : IsPt a u)
    (hb : IsPt b v) (hc : IsPt c w) (hd : IsPt d (u + v + w)) :
    Diagonal On a b c d p q r ↔ IsPt p (u + v) ∧ IsPt q (u + w) ∧ IsPt r (v + w) := by
  have h1 := meet_iff (p := p) h ha hb hc hd
  have h2 := meet_iff (p := q) h.swap ha hc hb (by rwa [add_right_comm] at hd)
  have h3 := meet_iff (p := r) h.rot hb hc ha (by rwa [add_assoc, add_comm] at hd)
  unfold Diagonal
  rw [h1, h2, and_comm (a := Col On a d r), h3]

/-- The sums of two of three independent vectors are dependent exactly if `1 + 1 = 0`. -/
theorem sums_indep_iff {u v w : Fin 3 → K} (h : Indep u v w) :
    ¬ Indep (u + v) (u + w) (v + w) ↔ (1 : K) + 1 = 0 := by
  constructor
  · contrapose!
    intro h2 x y z e
    obtain ⟨h3, h4, h5⟩ := h (x + y) (x + z) (y + z) (by
      rw [← e]; simp only [add_smul, smul_add]; abel)
    have hy : y = -x := eq_neg_of_add_eq_zero_right h3
    have hz : z = -x := eq_neg_of_add_eq_zero_right h4
    have hx : (1 + 1) * -x = 0 := by rw [add_mul, one_mul]; rwa [hy, hz] at h5
    have : x = 0 := neg_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left h2)
    subst this
    exact ⟨rfl, by simpa using hy, by simpa using hz⟩
  · intro h2 h3
    refine one_ne_zero (h3 1 1 1 ?_).1
    have : (1 + 1 : K) • (u + v + w) = 0 := by rw [h2, zero_smul]
    rw [← this]
    simp only [add_smul, smul_add, one_smul]
    abel

/-- The diagonal points exist, each is the only one, and they lie on a line iff `1 + 1 = 0`. -/
theorem diagonal {a b c d : Pt K} (h : Quad On a b c d) :
    (∃ p q r, ∀ p' q' r', Diagonal On a b c d p' q' r' ↔ p' = p ∧ q' = q ∧ r' = r) ∧
    ∀ p q r, Diagonal On a b c d p q r → (Col On p q r ↔ (1 : K) + 1 = 0) := by
  obtain ⟨u, v, w, hi, ha, hb, hc, hd⟩ := exists_frame h
  have nz : ∀ {u v w : Fin 3 → K}, Indep u v w → u + v ≠ 0 := fun hi e =>
    one_ne_zero (hi 1 1 0 (by simpa using e)).1
  constructor
  · refine ⟨mk K _ (nz hi), mk K _ (nz hi.swap), mk K _ (nz hi.rot), fun p q r => ?_⟩
    rw [diagonal_iff hi ha hb hc hd]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.2, h2.2, h3.2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩⟩
  · intro p q r hD
    obtain ⟨h1, h2, h3⟩ := (diagonal_iff hi ha hb hc hd).1 hD
    rw [← sums_indep_iff hi, ← not_col_iff h1 h2 h3, not_not]

theorem indep_std : Indep (![1, 0, 0] : Fin 3 → K) ![0, 1, 0] ![0, 0, 1] := by
  intro x y z e
  exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1, by simpa using congrFun e 2⟩

end Vectors

section Finite
/-! ### Planes over finite fields, by a list of their points -/
variable {K : Type*} [Field K]

/-- The line with the equation `u 0 * x + u 1 * y + u 2 * z = 0`. -/
def eqn (u : Fin 3 → K) : Submodule K (Fin 3 → K) where
  carrier := {v | u ⬝ᵥ v = 0}
  add_mem' h h' := by simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' c v h := by simp_all [dotProduct_smul]

theorem mem_eqn {u v : Fin 3 → K} : v ∈ eqn u ↔ u ⬝ᵥ v = 0 := Iff.rfl

/-- Every line has an equation. -/
theorem exists_eqn (l : Ln K) : ∃ u, u ≠ 0 ∧ l.1 ≤ eqn u := by
  have : l.1 < ⊤ := lt_top_iff_ne_top.2 fun h => by
    have := l.2
    rw [h, finrank_top] at this
    simp at this
  obtain ⟨f, hf, h⟩ := l.1.exists_le_ker_of_lt_top this
  refine ⟨fun i => f (Pi.single i 1), fun h0 => hf ?_, fun v hv => ?_⟩
  · refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    simpa using congrFun h0 i
  · have h1 : f v = 0 := h hv
    rw [mem_eqn, ← h1, dotProduct]
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

theorem finrank_eqn {u : Fin 3 → K} (hu : u ≠ 0) : finrank K (eqn u) = 2 := by
  let f : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v => u ⬝ᵥ v, map_add' := fun v w => dotProduct_add u v w,
      map_smul' := fun c v => dotProduct_smul c u v }
  have hf : f ≠ 0 := by
    intro h
    apply hu
    funext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [f] using this
  have h1 := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf), finrank_top] at h1
  have h2 : eqn u = LinearMap.ker f := by ext v; rfl
  rw [h2]
  simp at h1
  omega

/-- The lines are exactly those given by an equation. -/
theorem exists_eq_eqn (l : Ln K) : ∃ u, ∃ h : u ≠ 0, l = ⟨eqn u, finrank_eqn h⟩ := by
  obtain ⟨u, hu, h⟩ := exists_eqn l
  exact ⟨u, hu, Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (by rw [l.2, finrank_eqn hu]))⟩

/-- A list `v` with one vector of each point also lists the lines, by their equations. -/
theorem exists_list {n : ℕ} (v : Fin n → Fin 3 → K) (h0 : ∀ i, v i ≠ 0)
    (h1 : ∀ w : Fin 3 → K, w ≠ 0 → ∃ i, ∃ c : K, c ≠ 0 ∧ c • v i = w)
    (h2 : ∀ i j, i ≠ j → ∃ k, v i ⬝ᵥ v k = 0 ∧ v j ⬝ᵥ v k ≠ 0) :
    ∃ (e : Fin n ≃ Pt K) (f : Fin n ≃ Ln K), (∀ i, e i = mk K (v i) (h0 i)) ∧
      (∀ j, (f j).1 = eqn (v j)) ∧ ∀ i j, On (e i) (f j) ↔ v j ⬝ᵥ v i = 0 := by
  have he : Function.Bijective fun i => mk K (v i) (h0 i) := by
    constructor
    · intro i j hij
      by_contra hne
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hij
      obtain ⟨k, h3, h4⟩ := h2 i j hne
      rw [← hc, smul_dotProduct, smul_eq_mul] at h3
      have hc0 := (mul_eq_zero.1 h3).resolve_right h4
      exact h0 i (by rw [← hc, hc0, zero_smul])
    · intro p
      induction p using Projectivization.ind with | h w hw =>
      obtain ⟨i, c, -, hc⟩ := h1 w hw
      exact ⟨i, ((mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hc⟩).symm⟩
  have hf : Function.Bijective fun j => (⟨eqn (v j), finrank_eqn (h0 j)⟩ : Ln K) := by
    constructor
    · intro i j hij
      by_contra hne
      obtain ⟨k, h3, h4⟩ := h2 i j hne
      have h5 : eqn (v i) = eqn (v j) := congrArg Subtype.val hij
      exact h4 (h5 ▸ (mem_eqn.2 h3) : v k ∈ eqn (v j))
    · intro l
      obtain ⟨u, hu, rfl⟩ := exists_eq_eqn l
      obtain ⟨i, c, hc, rfl⟩ := h1 u hu
      refine ⟨i, Subtype.ext (Submodule.ext fun w => ?_)⟩
      change v i ⬝ᵥ w = 0 ↔ (c • v i) ⬝ᵥ w = 0
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  refine ⟨Equiv.ofBijective _ he, Equiv.ofBijective _ hf, fun i => rfl, fun j => rfl, fun i j => ?_⟩
  exact (isPt_mk (h0 i)).on_iff _

end Finite

instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The seven vectors different from `0` over the field with two elements. -/
def seven : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- The incidence of the plane with seven points on the numbers `0, ..., 6`. -/
def I7 (i j : Fin 7) : Prop := seven j ⬝ᵥ seven i = 0

instance (i j : Fin 7) : Decidable (I7 i j) := inferInstanceAs (Decidable (_ = _))

theorem exists_seven : ∃ (e : Fin 7 ≃ Pt (ZMod 2)) (f : Fin 7 ≃ Ln (ZMod 2)),
    ∀ i j, On (e i) (f j) ↔ I7 i j := by
  obtain ⟨e, f, -, -, h⟩ := exists_list seven (by decide) (by decide) (by decide)
  exact ⟨e, f, h⟩

section Transfer
variable {P L P' L' : Type*} {I : P → L → Prop} {J : P' → L' → Prop}

theorem col_transfer (e : P' ≃ P) (f : L' ≃ L) (h : ∀ i j, I (e i) (f j) ↔ J i j) (a b c : P') :
    Col I (e a) (e b) (e c) ↔ Col J a b c := by
  unfold Col
  rw [← f.exists_congr_right]
  simp only [h]

end Transfer

instance (a b c : Fin 7) : Decidable (Col I7 a b c) := by unfold Col; infer_instance

/-- What is said below about the diagonal points `p, q, r` of `a, b, c, d`, on numbers. -/
def Rest (a b c d p q r : Fin 7) : Prop :=
  (¬p = q ∧ ¬p = r ∧ ¬q = r) ∧
    (∀ x, (x = p ∨ x = q ∨ x = r) ↔ (¬x = a ∧ ¬x = b ∧ ¬x = c ∧ ¬x = d)) ∧
    ∃ l, ∀ x, I7 x l ↔ x = p ∨ x = q ∨ x = r

instance (a b c d p q r : Fin 7) : Decidable (Rest a b c d p q r) := by
  unfold Rest; infer_instance

theorem rest : ∀ a b c, ¬ Col I7 a b c → ∀ d, ¬ Col I7 a b d → ¬ Col I7 a c d → ¬ Col I7 b c d →
    ∀ p, Col I7 a b p → Col I7 c d p → ∀ q, Col I7 a c q → Col I7 b d q →
    ∀ r, Col I7 a d r → Col I7 b c r → Rest a b c d p q r := by
  decide +kernel

/-- In the plane with seven points the diagonal points are the other three points, and a line. -/
theorem seven_diagonal {a b c d p q r : Pt (ZMod 2)} (h : Quad On a b c d)
    (hD : Diagonal On a b c d p q r) :
    (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧ (∀ x, (x = p ∨ x = q ∨ x = r) ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)) ∧
      ∃ l, ∀ x, On x l ↔ x = p ∨ x = q ∨ x = r := by
  obtain ⟨e, f, hef⟩ := exists_seven
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  obtain ⟨d, rfl⟩ := e.surjective d
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  obtain ⟨r, rfl⟩ := e.surjective r
  simp only [Quad, Diagonal, col_transfer e f hef] at h hD
  rw [← f.exists_congr_right]
  simp only [← e.forall_congr_right, hef, e.injective.eq_iff, ne_eq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ := hD
  exact rest a b c h1 d h2 h3 h4 p h5 h6 q h7 h8 r h9 h10

section Parallelogram
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The diagonals of the parallelogram with the corners `a, b, d, c` in this order. -/
theorem parallelogram {a b c d : V} (hp : b - a = d - c) (h : AffineIndependent K ![a, b, c]) :
    line[K, a, b].Parallel line[K, c, d] ∧ line[K, a, c].Parallel line[K, b, d] ∧
    ((1 : K) + 1 = 0 → line[K, a, d].Parallel line[K, b, c] ∧ line[K, a, d] ≠ line[K, b, c]) ∧
    ((1 : K) + 1 ≠ 0 → ∃ m : V, (1 + 1 : K) • m = a + d ∧ (1 + 1 : K) • m = b + c ∧
      ∀ x, (x ∈ line[K, a, d] ∧ x ∈ line[K, b, c]) ↔ x = m) := by
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = a + v := ⟨c - a, by abel⟩
  obtain rfl : d = a + u + v := by
    rw [add_sub_cancel_left] at hp
    rw [hp]; abel
  have hi : ∀ s t : K, s • u + t • v = 0 → s = 0 ∧ t = 0 := by
    rw [affineIndependent_iff_linearIndependent_vsub K _ (0 : Fin 3)] at h
    have h1 := h.comp (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → {x : Fin 3 // x ≠ 0})
      (by decide)
    have h2 : LinearIndependent K ![u, v] := by
      convert h1 using 1
      ext i
      fin_cases i <;> simp
    exact LinearIndependent.pair_iff.1 h2
  have hm : ∀ x : V, (x ∈ line[K, a, a + u + v] ∧ x ∈ line[K, a + u, a + v]) ↔
      ∃ s : K, s + s = 1 ∧ x = a + s • (u + v) := by
    intro x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    constructor
    · rintro ⟨⟨s, rfl⟩, t, e⟩
      obtain ⟨h1, h2⟩ := hi (s + t - 1) (s - t) (by
        rw [← sub_eq_zero.2 e.symm]
        simp only [add_smul, sub_smul, smul_add, smul_sub, one_smul]; abel)
      obtain rfl := sub_eq_zero.1 h2
      exact ⟨s, sub_eq_zero.1 h1, by simp only [smul_add, smul_sub]; abel⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, by simp only [smul_add, smul_sub]; abel⟩, s, ?_⟩
      have : u = s • u + s • u := by rw [← add_smul, hs, one_smul]
      calc s • (a + v - (a + u)) + (a + u) = s • v - s • u + (a + u) := by
            simp only [smul_add, smul_sub]; abel
        _ = s • v - s • u + (a + (s • u + s • u)) := by rw [← this]
        _ = a + s • (u + v) := by rw [smul_add]; abel
  refine ⟨?_, ?_, fun h2 => ⟨?_, fun h3 => ?_⟩, fun h2 => ?_⟩
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq]
    simp only [vectorSpan_pair, vsub_eq_sub]
    congr 2
    abel
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq]
    simp only [vectorSpan_pair, vsub_eq_sub]
    congr 2
    abel
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq]
    simp only [vectorSpan_pair, vsub_eq_sub]
    have hu : u + u = 0 := by
      have : (1 + 1 : K) • u = 0 := by rw [h2, zero_smul]
      rwa [add_smul, one_smul] at this
    have : a + u - (a + v) = -(a - (a + u + v)) + -(v + v) := by abel
    have hv : v + v = 0 := by
      have : (1 + 1 : K) • v = 0 := by rw [h2, zero_smul]
      rwa [add_smul, one_smul] at this
    rw [this, hv, neg_zero, add_zero, ← Set.neg_singleton, Submodule.span_neg]
  · have h4 := left_mem_affineSpan_pair K a (a + u + v)
    obtain ⟨s, hs, -⟩ := (hm a).1 ⟨h4, h3 ▸ h4⟩
    have : (1 + 1) * s = 1 := by rw [add_mul, one_mul, hs]
    rw [h2, zero_mul] at this
    exact zero_ne_one this
  · have h3 : (1 + 1 : K)⁻¹ + (1 + 1 : K)⁻¹ = 1 := by
      have := mul_inv_cancel₀ h2
      rwa [add_mul, one_mul] at this
    have h4 : ∀ x : V, x = (1 + 1 : K)⁻¹ • x + (1 + 1 : K)⁻¹ • x := fun x => by
      rw [← add_smul, h3, one_smul]
    have h5 : (1 + 1 : K) • (a + (1 + 1 : K)⁻¹ • (u + v)) = a + a + (u + v) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ h2, one_smul, add_smul, one_smul]
    refine ⟨a + (1 + 1 : K)⁻¹ • (u + v), by rw [h5]; abel, by rw [h5]; abel, fun x => ?_⟩
    rw [hm]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : (1 + 1) * s = 1 := by rw [add_mul, one_mul, hs]
      rw [eq_inv_of_mul_eq_one_right this]
    · rintro rfl
      exact ⟨_, h3, rfl⟩

end Parallelogram

theorem ne_std {K : Type*} [DivisionRing K] :
    (![1, 0, 0] : Fin 3 → K) ≠ 0 ∧ (![0, 1, 0] : Fin 3 → K) ≠ 0 ∧ (![0, 0, 1] : Fin 3 → K) ≠ 0 ∧
    (![1, 1, 1] : Fin 3 → K) ≠ 0 ∧ (![1, 1, 0] : Fin 3 → K) ≠ 0 ∧ (![1, 0, 1] : Fin 3 → K) ≠ 0 ∧
    (![0, 1, 1] : Fin 3 → K) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  exacts [one_ne_zero (congrFun h 0), one_ne_zero (congrFun h 1), one_ne_zero (congrFun h 2),
    one_ne_zero (congrFun h 0), one_ne_zero (congrFun h 0), one_ne_zero (congrFun h 0),
    one_ne_zero (congrFun h 1)]

/-- The claim `m5`. -/
theorem certificate (K : Type*) [DivisionRing K] :
    -- four points, no three on a line: each pairing gives exactly one diagonal point, and the
    -- three diagonal points lie on a line iff `1 + 1 = 0`
    (∀ a b c d : Pt K, Quad On a b c d →
      (∃ p q r, ∀ p' q' r', Diagonal On a b c d p' q' r' ↔ p' = p ∧ q' = q ∧ r' = r) ∧
      ∀ p q r, Diagonal On a b c d p q r → (Col On p q r ↔ (1 : K) + 1 = 0)) ∧
    -- the diagonal points of `[1:0:0]`, `[0:1:0]`, `[0:0:1]`, `[1:1:1]`
    (∀ a b c d : Pt K, a = mk K ![1, 0, 0] ne_std.1 → b = mk K ![0, 1, 0] ne_std.2.1 →
      c = mk K ![0, 0, 1] ne_std.2.2.1 → d = mk K ![1, 1, 1] ne_std.2.2.2.1 →
      Quad On a b c d ∧ ∀ p q r, Diagonal On a b c d p q r ↔
        p = mk K ![1, 1, 0] ne_std.2.2.2.2.1 ∧ q = mk K ![1, 0, 1] ne_std.2.2.2.2.2.1 ∧
        r = mk K ![0, 1, 1] ne_std.2.2.2.2.2.2) ∧
    -- the determinant of these three vectors over a field
    (∀ (F : Type*) [Field F], (!![1, 1, 0; 1, 0, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) F).det = -2) ∧
    -- the plane over the field with two elements
    (Nat.card (Pt (ZMod 2)) = 7 ∧ Nat.card (Ln (ZMod 2)) = 7 ∧
      (∀ l : Ln (ZMod 2), Nat.card {p : Pt (ZMod 2) // On p l} = 3) ∧
      ∀ a b c d p q r : Pt (ZMod 2), Quad On a b c d → Diagonal On a b c d p q r →
        (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧
        (∀ x, (x = p ∨ x = q ∨ x = r) ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)) ∧
        ∃ l, ∀ x, On x l ↔ x = p ∨ x = q ∨ x = r) ∧
    -- a parallelogram with the corners `a, b, d, c` in this order, in any affine space over `K`
    ∀ (V : Type*) [AddCommGroup V] [Module K V] (a b c d : V), b - a = d - c →
      AffineIndependent K ![a, b, c] →
      line[K, a, b].Parallel line[K, c, d] ∧ line[K, a, c].Parallel line[K, b, d] ∧
      ((1 : K) + 1 = 0 → line[K, a, d].Parallel line[K, b, c] ∧ line[K, a, d] ≠ line[K, b, c]) ∧
      ((1 : K) + 1 ≠ 0 → ∃ m : V, (1 + 1 : K) • m = a + d ∧ (1 + 1 : K) • m = b + c ∧
        ∀ x, (x ∈ line[K, a, d] ∧ x ∈ line[K, b, c]) ↔ x = m) := by
  refine ⟨fun a b c d h => diagonal h, ?_, fun F _ => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro a b c d rfl rfl rfl rfl
    have e : (![1, 1, 1] : Fin 3 → K) = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] := by simp
    have e1 : (![1, 1, 0] : Fin 3 → K) = ![1, 0, 0] + ![0, 1, 0] := by simp
    have e2 : (![1, 0, 1] : Fin 3 → K) = ![1, 0, 0] + ![0, 0, 1] := by simp
    have e3 : (![0, 1, 1] : Fin 3 → K) = ![0, 1, 0] + ![0, 0, 1] := by simp
    have hd := isPt_mk (K := K) ne_std.2.2.2.1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun p q r => ?_⟩
    · exact (not_col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _)).2 indep_std
    all_goals try
      refine (not_col_iff (isPt_mk _) (isPt_mk _) (isPt_mk _)).2 fun x y z h => ?_
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val, smul_eq_mul, mul_one,
        mul_zero, add_zero, zero_add] at h0 h1 h2
      simp_all only [add_zero, and_self]
    rw [diagonal_iff indep_std (isPt_mk _) (isPt_mk _) (isPt_mk _) (e ▸ hd), ← e1, ← e2, ← e3]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.2, h2.2, h3.2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩⟩
  · rw [Matrix.det_fin_three]
    simp
    norm_num
  · obtain ⟨e, -⟩ := exists_seven
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  · obtain ⟨-, f, -⟩ := exists_seven
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro l
    obtain ⟨e, f, h⟩ := exists_seven
    obtain ⟨j, rfl⟩ := f.surjective l
    rw [← Nat.card_congr (e.subtypeEquiv (p := fun i => I7 i j) fun i => (h i j).symm),
      Nat.card_eq_fintype_card]
    revert j
    decide
  · exact fun a b c d p q r => seven_diagonal
  · exact fun V _ _ a b c d => parallelogram

end Arche.Developments.HalfOfGlass.Claim5
