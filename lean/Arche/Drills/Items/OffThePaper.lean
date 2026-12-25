import Arche.Drills.Items.BoatInThePainting
import Arche.Drills.Items.TwoRails
import Arche.Lessons.First.G1Infinity.Duality

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.geo.infinity.duality.off-the-paper.yaml`.

Projective spaces and their flats are those of `G1Infinity.Dimension`: a projective space of dimension
`n` over a field `K` is `ℙ K W` with `dim W = n + 1`, a flat of dimension `d` is a set `F` with
`HasDim F d`, and `IsJoin F G J` says that `J` is the smallest flat around `F` and `G`. The partner of a
flat `F` is `perp F`, a flat of `ℙ K (Dual K W)`, as in `G1Infinity.Duality`. `IsPt P w` says that `P` is
the point of the vector `w`.
-/

namespace Arche.Drills.Items.OffThePaper

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.Dimension Arche.Lessons.First.G1Infinity.Duality
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt pmap pmap_injective finrank_sup)
open Arche.Lessons.First.G1Affine.PlanesInFour (sp finrank_sp finrank_sp_inf)
open Arche.Drills.Items.TwoRails (pt pt_eq_iff empty_dim)

/-! ### Flats and their partners -/

section Tools
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem mem_iff {P : ℙ K W} {w : W} (h : IsPt P w) (U : Submodule K W) : P ∈ projFlat U ↔ w ∈ U := by
  obtain ⟨h0, rfl⟩ := h
  exact mk_mem h0

/-- The line through the points `P` and `Q` (for `P ≠ Q`): the points of the combinations of their
vectors. -/
def ln (P Q : ℙ K W) : Set (ℙ K W) := projFlat (P.submodule ⊔ Q.submodule)

theorem ln_dim {P Q : ℙ K W} (h : P ≠ Q) : HasDim (ln P Q) 1 := by
  have := finrank_sup h
  exact hasDim_projFlat.2 ⟨.of_finrank_pos (by omega), by omega⟩

theorem mem_ln {P Q R : ℙ K W} {u v w : W} (hR : IsPt R u) (h : IsPt P v) (h' : IsPt Q w) :
    R ∈ ln P Q ↔ ∃ s t : K, s • v + t • w = u := by
  rw [ln, mem_iff hR, h.sup h', Submodule.mem_span_pair]

theorem left_mem_ln (P Q : ℙ K W) : P ∈ ln P Q := by
  obtain ⟨v, hv⟩ := IsPt.exists P
  obtain ⟨w, hw⟩ := IsPt.exists Q
  exact (mem_ln hv hv hw).2 ⟨1, 0, by simp⟩

theorem right_mem_ln (P Q : ℙ K W) : Q ∈ ln P Q := by
  obtain ⟨v, hv⟩ := IsPt.exists P
  obtain ⟨w, hw⟩ := IsPt.exists Q
  exact (mem_ln hw hv hw).2 ⟨0, 1, by simp⟩

theorem singleton_eq (P : ℙ K W) : ({P} : Set (ℙ K W)) = projFlat P.submodule := by
  obtain ⟨v, hv⟩ := IsPt.exists P
  ext Q
  obtain ⟨w, hw⟩ := IsPt.exists Q
  rw [mem_iff hw, hv.submodule, Submodule.mem_span_singleton, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    obtain ⟨c, -, hc⟩ := hv.exists_smul hw
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact hw.of_smul.eq hv

theorem ln_isJoin (P Q : ℙ K W) : IsJoin {P} {Q} (ln P Q) := by
  rw [singleton_eq, singleton_eq]
  exact join_eq _ _

theorem isFlat {F : Set (ℙ K W)} {d : ℤ} (h : HasDim F d) : IsProjFlat F :=
  let ⟨U, h, _⟩ := h; ⟨U, h⟩

theorem point_dim (P : ℙ K W) : HasDim ({P} : Set (ℙ K W)) 0 := hasDim_zero_iff.2 ⟨P, rfl⟩

/-- A flat inside a flat of the same finite dimension is this flat. -/
theorem eq_of_subset {F G : Set (ℙ K W)} {d : ℤ} (hF : HasDim F d) (hG : HasDim G d) (h : F ⊆ G) :
    F = G := by
  obtain ⟨U, rfl, _, hU⟩ := hF
  obtain ⟨T, rfl, _, hT⟩ := hG
  exact congrArg projFlat (Submodule.eq_of_le_of_finrank_eq (projFlat_subset.1 h) (by omega))

/-- The only line through two different points. -/
theorem eq_ln {P Q : ℙ K W} (h : P ≠ Q) {l : Set (ℙ K W)} (hl : HasDim l 1) (hP : P ∈ l)
    (hQ : Q ∈ l) : l = ln P Q :=
  (eq_of_subset (ln_dim h) hl ((ln_isJoin P Q).2 ⟨(isFlat hl), by simpa, by simpa⟩)).symm

theorem existsUnique_line {P Q : ℙ K W} (h : P ≠ Q) :
    ∃! l : Set (ℙ K W), HasDim l 1 ∧ P ∈ l ∧ Q ∈ l :=
  ⟨ln P Q, ⟨ln_dim h, left_mem_ln P Q, right_mem_ln P Q⟩, fun _ ⟨h1, h2, h3⟩ => eq_ln h h1 h2 h3⟩

/-- A flat that is not inside a hyperplane meets it in a flat of one dimension less. -/
theorem cut [FiniteDimensional K W] {n d : ℤ} (hn : (finrank K W : ℤ) = n + 1) {F H : Set (ℙ K W)}
    (hF : HasDim F d) (hH : HasDim H (n - 1)) (h : ¬ F ⊆ H) : HasDim (F ∩ H) (d - 1) := by
  obtain ⟨U, rfl, _, hU⟩ := hF
  obtain ⟨T, rfl, _, hT⟩ := hH
  rw [projFlat_subset] at h
  have h1 : T < U ⊔ T := lt_of_le_of_ne le_sup_right fun e => h (by rw [e]; exact le_sup_left)
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  have h3 := (U ⊔ T).finrank_le
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [inter_eq]
  exact hasDim_projFlat.2 ⟨inferInstance, by omega⟩

/-- Two different lines of a projective plane have exactly one common point. -/
theorem meet_point (hW : finrank K W = 3) {l m : Set (ℙ K W)} (hl : HasDim l 1) (hm : HasDim m 1)
    (h : l ≠ m) : ∃ P, l ∩ m = {P} := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  exact hasDim_zero_iff.1 (cut (n := 2) (by rw [hW]; norm_num) hl hm fun e =>
    h (eq_of_subset hl hm e))

variable [FiniteDimensional K W]

/-- Each flat of the dual space is the partner of a flat, with the right dimension. -/
theorem exists_partner {n : ℤ} (hn : (finrank K W : ℤ) = n + 1) {G : Set (ℙ K (Dual K W))} {d : ℤ}
    (hG : HasDim G (n - 1 - d)) : ∃ F : Set (ℙ K W), HasDim F d ∧ perp F = G := by
  obtain ⟨F, hF, rfl⟩ := (perp_bijOn (K := K) (W := W)).surjOn (show IsProjFlat G from isFlat hG)
  obtain ⟨U, rfl⟩ := hF
  have hU : HasDim (projFlat U) (finrank K U - 1) := hasDim_projFlat.2 ⟨inferInstance, by ring⟩
  have := (perp_hasDim hn hU).unique hG
  exact ⟨_, by rwa [show (finrank K U : ℤ) - 1 = d by linarith] at hU, rfl⟩

/-- "There is exactly one flat of this dimension" is read in the space or in the dual space. -/
theorem existsUnique_perp {n : ℤ} (hn : (finrank K W : ℤ) = n + 1) (d : ℤ)
    (p : Set (ℙ K (Dual K W)) → Prop) :
    (∃! G, HasDim G (n - 1 - d) ∧ p G) ↔ ∃! F : Set (ℙ K W), HasDim F d ∧ p (perp F) := by
  constructor
  · rintro ⟨G, ⟨hG, h⟩, hu⟩
    obtain ⟨F, hF, rfl⟩ := exists_partner hn hG
    exact ⟨F, ⟨hF, h⟩, fun F' ⟨h1, h2⟩ =>
      perp_bijOn.injOn (isFlat h1) (isFlat hF) (hu _ ⟨perp_hasDim hn h1, h2⟩)⟩
  · rintro ⟨F, ⟨hF, h⟩, hu⟩
    refine ⟨perp F, ⟨perp_hasDim hn hF, h⟩, fun G ⟨h1, h2⟩ => ?_⟩
    obtain ⟨F', hF', rfl⟩ := exists_partner hn h1
    rw [hu F' ⟨hF', h2⟩]

omit [FiniteDimensional K W] in
/-- `X` lies on `F` exactly if the partner of `F` is inside that of `X`. -/
theorem mem_iff_perp {X : ℙ K W} {F : Set (ℙ K W)} (hF : IsProjFlat F) :
    X ∈ F ↔ perp F ⊆ perp {X} := by
  rw [← perp_subset_iff (isFlat (point_dim X)) hF, Set.singleton_subset_iff]

omit [FiniteDimensional K W] in
theorem existsUnique_point {S : Set (ℙ K W)} :
    (∃! p, p ∈ S) ↔ ∃! F : Set (ℙ K W), HasDim F 0 ∧ F ⊆ S := by
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨{p}, ⟨point_dim p, by simpa⟩, ?_⟩
    rintro F ⟨hF, h⟩
    obtain ⟨q, rfl⟩ := hasDim_zero_iff.1 hF
    rw [hu q (by simpa using h)]
  · rintro ⟨F, ⟨hF, h⟩, hu⟩
    obtain ⟨p, rfl⟩ := hasDim_zero_iff.1 hF
    exact ⟨p, by simpa using h, fun q hq =>
      Set.singleton_injective (hu {q} ⟨point_dim q, by simpa using hq⟩)⟩

end Tools

/-! ### Lines and points by numbers -/

section Coordinates
variable {K : Type*} [Field K]

/-- The line `ax + by + cz = 0` of the projective plane: the points `[x : y : z]` whose vectors satisfy
the equation. -/
noncomputable def line (a b c : K) : Set (ℙ K (K × K × K)) :=
  projFlat (LinearMap.ker (a • LinearMap.fst K K (K × K) +
    b • (LinearMap.fst K K K ∘ₗ LinearMap.snd K K (K × K)) +
    c • (LinearMap.snd K K K ∘ₗ LinearMap.snd K K (K × K))))

theorem pt_mem {a b c x y z : K} (hn : (x, y, z) ≠ 0) :
    pt x y z hn ∈ line a b c ↔ a * x + b * y + c * z = 0 := by
  rw [pt, line, mk_mem, LinearMap.mem_ker]
  simp

theorem pt_isPt {x y z : K} (hn : (x, y, z) ≠ 0) : IsPt (pt x y z hn) (x, y, z) := ⟨hn, rfl⟩

theorem exists_pt (p : ℙ K (K × K × K)) : ∃ x y z, ∃ hn : (x, y, z) ≠ 0, p = pt x y z hn := by
  induction p using Projectivization.ind with
  | h w hw => exact ⟨w.1, w.2.1, w.2.2, hw, rfl⟩

theorem finrank_three : finrank K (K × K × K) = 3 := by simp

/-- The set `line a b c` is a line as soon as one of the numbers is not zero. -/
theorem line_dim {a b c : K} (h : (a, b, c) ≠ 0) : HasDim (line a b c) 1 := by
  have h1 : IsHyperplane (line a b c) := by
    refine ⟨_, fun e => h ?_, rfl⟩
    have e1 := LinearMap.congr_fun e (1, 0, 0)
    have e2 := LinearMap.congr_fun e (0, 1, 0)
    have e3 := LinearMap.congr_fun e (0, 0, 1)
    simp at e1 e2 e3
    simp [e1, e2, e3]
  simpa using (isHyperplane_iff (n := 2) (by rw [finrank_three]; norm_num)).1 h1

end Coordinates

/-- `line-through-two`. The equation `ax + by + z = 0` is an equation of the line through
`[1 : 1 : 1]` and `[1 : 2 : 4]` exactly for `a = 2`, `b = -3`. The two points demand
`a + b + 1 = 0` and `a + 2b + 4 = 0`, and nothing else is needed. -/
theorem line_through_two :
    let P : ℙ ℚ (ℚ × ℚ × ℚ) := pt 1 1 1 (by simp)
    let Q : ℙ ℚ (ℚ × ℚ × ℚ) := pt 1 2 4 (by simp)
    P ≠ Q ∧
    (∃! l : Set (ℙ ℚ (ℚ × ℚ × ℚ)), HasDim l 1 ∧ P ∈ l ∧ Q ∈ l) ∧
    HasDim (ln P Q) 1 ∧ P ∈ ln P Q ∧ Q ∈ ln P Q ∧
    (∀ a b : ℚ, line a b 1 = ln P Q ↔ a = 2 ∧ b = -3) ∧
    (∀ a b : ℚ, (P ∈ line a b 1 ↔ a + b + 1 = 0) ∧ (Q ∈ line a b 1 ↔ a + 2 * b + 4 = 0)) ∧
    (∀ a b : ℚ, a + b + 1 = 0 ∧ a + 2 * b + 4 = 0 ↔ a = 2 ∧ b = -3) := by
  intro P Q
  have hne : P ≠ Q := by
    rw [Ne, pt_eq_iff]
    rintro ⟨c, h1, h2, -⟩
    linarith
  have h1 : ∀ a b : ℚ, (P ∈ line a b 1 ↔ a + b + 1 = 0) ∧ (Q ∈ line a b 1 ↔ a + 2 * b + 4 = 0) := by
    intro a b
    rw [pt_mem, pt_mem]
    constructor <;> constructor <;> intro h <;> linarith
  have h2 : ∀ a b : ℚ, a + b + 1 = 0 ∧ a + 2 * b + 4 = 0 ↔ a = 2 ∧ b = -3 := by
    intro a b
    constructor
    · rintro ⟨h, h'⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  refine ⟨hne, existsUnique_line hne, ln_dim hne, left_mem_ln _ _, right_mem_ln _ _, fun a b => ?_,
    h1, h2⟩
  rw [← h2, ← (h1 a b).1, ← (h1 a b).2]
  constructor
  · intro h
    rw [h]
    exact ⟨left_mem_ln _ _, right_mem_ln _ _⟩
  · rintro ⟨h, h'⟩
    exact eq_ln hne (line_dim (by simp)) h h'

/-- `common-point`. The lines `2x - y + z = 0` and `x + y - 4z = 0` have exactly one common point, and it
is `[1 : 3 : 1]`; it is `[1 : y : z]` only for `y = 3`, `z = 1`. The sum of the two equations is
`3x - 3z = 0`. -/
theorem common_point :
    HasDim (line (2 : ℚ) (-1) 1) 1 ∧ HasDim (line (1 : ℚ) 1 (-4)) 1 ∧
    line (2 : ℚ) (-1) 1 ∩ line 1 1 (-4) = {pt 1 3 1 (by simp)} ∧
    (∀ y z : ℚ, pt 1 y z (by simp) ∈ line (2 : ℚ) (-1) 1 ∩ line 1 1 (-4) ↔ y = 3 ∧ z = 1) ∧
    (∀ x y z : ℚ, (2 * x - y + z) + (x + y - 4 * z) = 3 * x - 3 * z) := by
  refine ⟨line_dim (by simp), line_dim (by simp), ?_, fun y z => ?_, fun x y z => by ring⟩
  · ext p
    obtain ⟨x, y, z, hn, rfl⟩ := exists_pt p
    rw [Set.mem_inter_iff, pt_mem, pt_mem, Set.mem_singleton_iff, pt_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, by ring, by linarith, by linarith⟩
    · rintro ⟨c, rfl, rfl, rfl⟩
      constructor <;> ring
  · rw [Set.mem_inter_iff, pt_mem, pt_mem]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num

/-! ### Find the partner -/

section Plane
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The three points lie on one line. -/
def OnOneLine (A B C : ℙ K W) : Prop := ∃ l, HasDim l 1 ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l

/-- No three of the four points lie on one line. -/
def NoThreePoints (A B C D : ℙ K W) : Prop :=
  ¬ OnOneLine A B C ∧ ¬ OnOneLine A B D ∧ ¬ OnOneLine A C D ∧ ¬ OnOneLine B C D

/-- `a, b, c, d` are lines, and no three of them go through one point. -/
def NoThreeLines (a b c d : Set (ℙ K W)) : Prop :=
  (HasDim a 1 ∧ HasDim b 1 ∧ HasDim c 1 ∧ HasDim d 1) ∧
  (¬ ∃ p, p ∈ a ∧ p ∈ b ∧ p ∈ c) ∧ (¬ ∃ p, p ∈ a ∧ p ∈ b ∧ p ∈ d) ∧
  (¬ ∃ p, p ∈ a ∧ p ∈ c ∧ p ∈ d) ∧ ¬ ∃ p, p ∈ b ∧ p ∈ c ∧ p ∈ d

/-- The sentence of the drill: the common point of the lines `AB` and `CD` lies on `l`. -/
def Sentence (A B C D : ℙ K W) (l : Set (ℙ K W)) : Prop := ∃ P, ln A B ∩ ln C D = {P} ∧ P ∈ l

/-- Option 0: the common point of `a` and `b` lies on `c`, and `d` goes through `L`. -/
def Option0 (a b c d : Set (ℙ K W)) (L : ℙ K W) : Prop := (∃ p, a ∩ b = {p} ∧ p ∈ c) ∧ L ∈ d

/-- Option 1: the line through the points `a ∩ b` and `c ∩ d` goes through `L`. -/
def Option1 (a b c d : Set (ℙ K W)) (L : ℙ K W) : Prop :=
  ∃ p q, a ∩ b = {p} ∧ c ∩ d = {q} ∧ p ≠ q ∧ L ∈ ln p q

/-- Option 2: the four lines go through `L`. -/
def Option2 (a b c d : Set (ℙ K W)) (L : ℙ K W) : Prop := L ∈ a ∧ L ∈ b ∧ L ∈ c ∧ L ∈ d

/-- Option 3: the points `a ∩ b` and `c ∩ d` are both equal to `L`. -/
def Option3 (a b c d : Set (ℙ K W)) (L : ℙ K W) : Prop := a ∩ b = {L} ∧ c ∩ d = {L}

/-- For points of which no three lie on a line, the lines `AB` and `CD` are different lines. -/
theorem NoThreePoints.lines {A B C D : ℙ K W} (hW : finrank K W = 3) (h : NoThreePoints A B C D) :
    A ≠ B ∧ C ≠ D ∧ ln A B ≠ ln C D := by
  -- two points always lie on a line, so equal points are excluded
  have key : ∀ X Y : ℙ K W, OnOneLine X X Y := by
    intro X Y
    have : FiniteDimensional K W := .of_finrank_pos (by omega)
    obtain ⟨l, h1, h2, h3⟩ := two_points_on_line hW X Y
    exact ⟨l, h1, h2, h2, h3⟩
  have hAB : A ≠ B := by rintro rfl; exact h.1 (key _ _)
  have hCD : C ≠ D := by
    rintro rfl
    obtain ⟨l, h1, h2, -, h3⟩ := key C A
    exact h.2.2.1 ⟨l, h1, h3, h2, h2⟩
  exact ⟨hAB, hCD, fun e => h.1 ⟨_, ln_dim hAB, left_mem_ln _ _, right_mem_ln _ _,
    e ▸ left_mem_ln _ _⟩⟩

/-- Four lines of which no three go through one point: `a ∩ b` and `c ∩ d` are two different points. -/
theorem NoThreeLines.points {a b c d : Set (ℙ K W)} (hW : finrank K W = 3)
    (h : NoThreeLines a b c d) : ∃ p q, a ∩ b = {p} ∧ c ∩ d = {q} ∧ p ≠ q := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  obtain ⟨⟨ha, hb, hc, hd⟩, h1, h2, h3, h4⟩ := h
  have meet : ∀ {l m : Set (ℙ K W)}, HasDim l 1 → HasDim m 1 → (l ∩ m).Nonempty := fun hl hm =>
    meet_of_le (n := 2) (by rw [hW]; norm_num) hl hm (by norm_num)
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨p, h5, h6⟩ := meet ha hc
    exact h1 ⟨p, h5, h5, h6⟩
  have hcd : c ≠ d := by
    rintro rfl
    obtain ⟨p, h5, h6⟩ := meet ha hc
    exact h3 ⟨p, h5, h6, h6⟩
  obtain ⟨p, hp⟩ := meet_point hW ha hb hab
  obtain ⟨q, hq⟩ := meet_point hW hc hd hcd
  refine ⟨p, q, hp, hq, ?_⟩
  rintro rfl
  have h5 : p ∈ a ∩ b := by rw [hp]; rfl
  have h6 : p ∈ c ∩ d := by rw [hq]; rfl
  exact h1 ⟨p, h5.1, h5.2, h6.1⟩

/-- A line of the plane is a point of the plane of lines, and "goes through" becomes "lies on". -/
theorem line_as_point (hW : finrank K W = 3) {a : Set (ℙ K W)} (ha : HasDim a 1) :
    ∃ A : ℙ K (Dual K W), perp a = {A} ∧ ∀ F, IsProjFlat F → (A ∈ perp F ↔ F ⊆ a) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have h := perp_hasDim (n := 2) (by rw [hW]; norm_num) ha
  norm_num at h
  obtain ⟨A, hA⟩ := hasDim_zero_iff.1 h
  exact ⟨A, hA, fun F hF => by rw [perp_subset_iff hF (isFlat ha), hA, Set.singleton_subset_iff]⟩

theorem point_as_line (hW : finrank K W = 3) (A : ℙ K (Dual K W)) :
    ∃ a : Set (ℙ K W), HasDim a 1 ∧ perp a = {A} ∧ ∀ F, IsProjFlat F → (A ∈ perp F ↔ F ⊆ a) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  obtain ⟨a, ha, hA⟩ := exists_partner (n := 2) (d := 1) (G := {A}) (by rw [hW]; norm_num)
    (by simpa using point_dim A)
  exact ⟨a, ha, hA, fun F hF => by rw [perp_subset_iff hF (isFlat ha), hA, Set.singleton_subset_iff]⟩

/-- The lines of the plane of lines are the partners of the points. -/
theorem lines_of_dual (hW : finrank K W = 3) {l : Set (ℙ K (Dual K W))} (hl : HasDim l 1) :
    ∃ X : ℙ K W, perp {X} = l := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  obtain ⟨F, hF, rfl⟩ := exists_partner (K := K) (W := W) (n := 2) (d := 0) (by rw [hW]; norm_num)
    (by simpa using hl)
  obtain ⟨X, rfl⟩ := hasDim_zero_iff.1 hF
  exact ⟨X, rfl⟩

theorem perp_point_dim (hW : finrank K W = 3) (X : ℙ K W) : HasDim (perp {X}) 1 := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  simpa using perp_hasDim (n := 2) (by rw [hW]; norm_num) (point_dim X)

/-- Three lines go through one point exactly if, as points of the plane of lines, they lie on a line. -/
theorem onOneLine_dual (hW : finrank K W = 3) {a b c : Set (ℙ K W)} (ha : HasDim a 1)
    (hb : HasDim b 1) (hc : HasDim c 1) {A B C : ℙ K (Dual K W)} (hA : perp a = {A})
    (hB : perp b = {B}) (hC : perp c = {C}) :
    OnOneLine A B C ↔ ∃ p, p ∈ a ∧ p ∈ b ∧ p ∈ c := by
  have key : ∀ {l : Set (ℙ K W)} {L : ℙ K (Dual K W)}, HasDim l 1 → perp l = {L} →
      ∀ p, p ∈ l ↔ L ∈ perp {p} := by
    intro l L hl hL p
    rw [mem_iff_perp (isFlat hl), hL, Set.singleton_subset_iff]
  constructor
  · rintro ⟨l, hl, h1, h2, h3⟩
    obtain ⟨X, rfl⟩ := lines_of_dual hW hl
    exact ⟨X, (key ha hA X).2 h1, (key hb hB X).2 h2, (key hc hC X).2 h3⟩
  · rintro ⟨X, h1, h2, h3⟩
    exact ⟨_, perp_point_dim hW X, (key ha hA X).1 h1, (key hb hB X).1 h2, (key hc hC X).1 h3⟩

/-- The line `AB` of the plane of lines is the partner of the common point of `a` and `b`. -/
theorem ln_dual {a b : Set (ℙ K W)} (ha : HasDim a 1) (hb : HasDim b 1) {A B : ℙ K (Dual K W)}
    [FiniteDimensional K W] (hA : perp a = {A}) (hB : perp b = {B}) : ln A B = perp (a ∩ b) := by
  have := perp_inter (isFlat ha) (isFlat hb)
  rw [hA, hB] at this
  exact (ln_isJoin A B).unique this

/-- Every projective plane has four points, no three on a line. -/
theorem four_points (hW : finrank K W = 3) : ∃ A B C D : ℙ K W, NoThreePoints A B C D := by
  obtain ⟨P, Q, v, hv, hP, hQ⟩ := BoatInThePainting.exists_frame 2 hW
  have h : BoatInThePainting.General (P 0) (P 1) (P 2) Q := by
    refine (BoatInThePainting.frame_three hW _ _ _ _).1 ⟨v, hv, fun i => ?_, hQ⟩
    fin_cases i
    exacts [hP 0, hP 1, hP 2]
  have key : ∀ {A B C : ℙ K W}, OnOneLine A B C → BoatInThePainting.OnOneLine A B C := by
    rintro A B C ⟨_, ⟨U, rfl, _, hU⟩, h1, h2, h3⟩
    have e : projFlat U = Arche.Lessons.First.G1Infinity.Lines.flat U := by
      ext X
      obtain ⟨x, hx⟩ := IsPt.exists X
      exact (mem_iff hx U).trans (hx.le_iff U).symm
    rw [e] at h1 h2 h3
    exact ⟨_, ⟨U, by omega, rfl⟩, h1, h2, h3⟩
  exact ⟨_, _, _, _, fun e => h.1 (key e), fun e => h.2.1 (key e), fun e => h.2.2.1 (key e),
    fun e => h.2.2.2 (key e)⟩

/-- Every projective plane has four lines, no three through one point. -/
theorem four_lines (hW : finrank K W = 3) : ∃ a b c d : Set (ℙ K W), NoThreeLines a b c d := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ :=
    four_points (K := K) (W := Dual K W) (by rw [Subspace.dual_finrank_eq, hW])
  obtain ⟨a, ha, hA, -⟩ := point_as_line hW A
  obtain ⟨b, hb, hB, -⟩ := point_as_line hW B
  obtain ⟨c, hc, hC, -⟩ := point_as_line hW C
  obtain ⟨d, hd, hD, -⟩ := point_as_line hW D
  rw [onOneLine_dual hW ha hb hc hA hB hC] at h1
  rw [onOneLine_dual hW ha hb hd hA hB hD] at h2
  rw [onOneLine_dual hW ha hc hd hA hC hD] at h3
  rw [onOneLine_dual hW hb hc hd hB hC hD] at h4
  exact ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, h1, h2, h3, h4⟩

end Plane

/-- `partner-in-the-plane`, for every projective plane `ℙ(W)` over every field.
First part: the sentence speaks of one point: for points `A, B, C, D`, no three on a line, `AB` and `CD`
are two different lines with exactly one common point.
Second part, the translation. Let `a, b, c, d` be lines, no three through one point, and `L` a point. In
the plane of lines `ℙ(W*)` these lines are points `A, B, C, D`, no three on a line, and `L` is a line.
There the joining line `AB` is the partner of the common point of `a` and `b`, and `CD` is that of `c` and
`d`. The sentence for `A, B, C, D` and the line of `L` says exactly option 1 for `a, b, c, d` and `L`.
Third part: the options 0, 2 and 3 are false for all such lines and every point `L`.
Fourth part: there are such lines, and for them option 1 holds for some points `L` and fails for others.
So none of the other options says the same. -/
theorem partner_in_the_plane (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (hW : finrank K W = 3) :
    (∀ A B C D : ℙ K W, NoThreePoints A B C D →
      HasDim (ln A B) 1 ∧ HasDim (ln C D) 1 ∧ ln A B ≠ ln C D ∧ ∃ P, ln A B ∩ ln C D = {P}) ∧
    (∀ (a b c d : Set (ℙ K W)) (L : ℙ K W), NoThreeLines a b c d →
      ∃ A B C D : ℙ K (Dual K W), perp a = {A} ∧ perp b = {B} ∧ perp c = {C} ∧ perp d = {D} ∧
        NoThreePoints A B C D ∧ HasDim (perp {L}) 1 ∧
        ln A B = perp (a ∩ b) ∧ ln C D = perp (c ∩ d) ∧
        (Sentence A B C D (perp {L}) ↔ Option1 a b c d L)) ∧
    (∀ (a b c d : Set (ℙ K W)) (L : ℙ K W), NoThreeLines a b c d →
      ¬ Option0 a b c d L ∧ ¬ Option2 a b c d L ∧ ¬ Option3 a b c d L) ∧
    (∃ a b c d : Set (ℙ K W), NoThreeLines a b c d) ∧
    (∀ a b c d : Set (ℙ K W), NoThreeLines a b c d →
      (∃ L, Option1 a b c d L) ∧ ∃ L, ¬ Option1 a b c d L) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have hW' : finrank K (Dual K W) = 3 := by rw [Subspace.dual_finrank_eq, hW]
  refine ⟨fun A B C D h => ?_, fun a b c d L h => ?_, fun a b c d L h => ⟨?_, ?_, ?_⟩,
    four_lines hW, fun a b c d h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.lines hW
    exact ⟨ln_dim h1, ln_dim h2, h3, meet_point hW (ln_dim h1) (ln_dim h2) h3⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := h.points hW
    obtain ⟨⟨ha, hb, hc, hd⟩, h1, h2, h3, h4⟩ := h
    obtain ⟨A, hA, -⟩ := line_as_point hW ha
    obtain ⟨B, hB, -⟩ := line_as_point hW hb
    obtain ⟨C, hC, -⟩ := line_as_point hW hc
    obtain ⟨D, hD, -⟩ := line_as_point hW hd
    have hn : NoThreePoints A B C D :=
      ⟨by rwa [onOneLine_dual hW ha hb hc hA hB hC], by rwa [onOneLine_dual hW ha hb hd hA hB hD],
        by rwa [onOneLine_dual hW ha hc hd hA hC hD], by rwa [onOneLine_dual hW hb hc hd hB hC hD]⟩
    have e1 := ln_dual ha hb hA hB
    have e2 := ln_dual hc hd hC hD
    refine ⟨A, B, C, D, hA, hB, hC, hD, hn, perp_point_dim hW L, e1, e2, ?_⟩
    -- the common point of `AB` and `CD` is the partner of the line `pq`
    have e3 : ln A B ∩ ln C D = perp (ln p q) := by
      rw [e1, e2, hp, hq, perp_join (isFlat (point_dim p)) (isFlat (point_dim q)) (ln_isJoin p q)]
    obtain ⟨P, hP, hP'⟩ := line_as_point hW (ln_dim hpq)
    have e4 : P ∈ perp {L} ↔ L ∈ ln p q := by
      rw [hP' _ (isFlat (point_dim L)), Set.singleton_subset_iff]
    constructor
    · rintro ⟨P', h5, h6⟩
      rw [e3, hP, Set.singleton_eq_singleton_iff] at h5
      exact ⟨p, q, hp, hq, hpq, e4.1 (h5 ▸ h6)⟩
    · rintro ⟨p', q', h5, h6, -, h7⟩
      rw [hp, Set.singleton_eq_singleton_iff] at h5
      rw [hq, Set.singleton_eq_singleton_iff] at h6
      subst h5 h6
      exact ⟨P, e3.trans hP, e4.2 h7⟩
  · rintro ⟨⟨p, h1, h2⟩, -⟩
    have h3 : p ∈ a ∩ b := by rw [h1]; rfl
    exact h.2.1 ⟨p, h3.1, h3.2, h2⟩
  · rintro ⟨h1, h2, h3, -⟩
    exact h.2.1 ⟨L, h1, h2, h3⟩
  · rintro ⟨h1, h2⟩
    have h3 : L ∈ a ∩ b := by rw [h1]; rfl
    have h4 : L ∈ c ∩ d := by rw [h2]; rfl
    exact h.2.1 ⟨L, h3.1, h3.2, h4.1⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := h.points hW
    refine ⟨⟨p, p, q, hp, hq, hpq, left_mem_ln p q⟩, ?_⟩
    obtain ⟨A, B, C, D, hn⟩ := four_points (K := K) hW
    by_contra! hall
    have key : ∀ L, L ∈ ln p q := by
      intro L
      obtain ⟨p', q', h5, h6, -, h7⟩ := hall L
      rw [hp, Set.singleton_eq_singleton_iff] at h5
      rw [hq, Set.singleton_eq_singleton_iff] at h6
      subst h5 h6
      exact h7
    exact hn.1 ⟨_, ln_dim hpq, key A, key B, key C⟩

section Space
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Flats that are spanned by some of the vectors of a basis: their dimensions, and the dimension of
their intersection. -/
theorem exists_flats (n : ℕ) (hW : finrank K W = n) (s t : Finset (Fin n)) :
    ∃ F G : Set (ℙ K W), HasDim F (s.card - 1) ∧ HasDim G (t.card - 1) ∧
      HasDim (F ∩ G) ((s ∩ t).card - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    have ht : t = ∅ := Finset.eq_empty_of_isEmpty t
    subst hs ht
    exact ⟨∅, ∅, by simpa using empty_dim, by simpa using empty_dim, by simpa using empty_dim⟩
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have hli := (finBasisOfFinrankEq K W hW).linearIndependent
  have h1 := finrank_sp hli s
  have h2 := finrank_sp hli t
  have h3 := finrank_sp_inf hli s t
  have h4 := Finset.card_union_add_card_inter s t
  refine ⟨_, _, hasDim_projFlat.2 ⟨inferInstance, by rw [h1]; ring⟩,
    hasDim_projFlat.2 ⟨inferInstance, by rw [h2]; ring⟩, ?_⟩
  rw [inter_eq]
  exact hasDim_projFlat.2 ⟨inferInstance, by omega⟩

theorem empty_of_dim {F : Set (ℙ K W)} (h : HasDim F (-1)) : F = ∅ :=
  (eq_of_subset empty_dim h (Set.empty_subset _)).symm

end Space

/-- `partner-in-space`, for every projective space `ℙ(W)` of dimension 3 over every field.
First the theorem of the drill, and then option 2: both are true.
Third part, the translation. Let `l` be a line and `E` a plane of `ℙ(W)`. In the space `ℙ(W*)` the plane
`E` is a point `P` and `l` is a line. `P` is not on this line exactly if `E` does not contain `l`; a point
lies in `l` and `E` exactly if its partner is a plane through both; and "there is exactly one plane"
says there "there is exactly one common point" here. In general a flat of dimension `d` becomes one of
dimension `2 - d`.
Option 0 is false: a line and a plane always have a common point, and there are a line and a plane that
does not contain it. Option 1 is false: some two different lines lie in no common plane.
Option 3 is true, but it is the partner of another theorem: through two different points there is exactly
one line. -/
theorem partner_in_space (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (hW : finrank K W = 4) :
    (∀ (l : Set (ℙ K W)) (P : ℙ K W), HasDim l 1 → P ∉ l →
      ∃! E : Set (ℙ K W), HasDim E 2 ∧ l ⊆ E ∧ P ∈ E) ∧
    (∀ l E : Set (ℙ K W), HasDim l 1 → HasDim E 2 → ¬ l ⊆ E → ∃! p, p ∈ l ∩ E) ∧
    ((∀ (F : Set (ℙ K W)) (d : ℤ), HasDim F d → HasDim (perp F) (2 - d)) ∧
      ∀ l E : Set (ℙ K W), HasDim l 1 → HasDim E 2 → ∃ P : ℙ K (Dual K W), perp E = {P} ∧
        HasDim (perp l) 1 ∧ (P ∉ perp l ↔ ¬ l ⊆ E) ∧
        (∀ p : ℙ K W, HasDim (perp {p}) 2 ∧ (p ∈ l ∩ E ↔ perp l ⊆ perp {p} ∧ P ∈ perp {p})) ∧
        ((∃! G : Set (ℙ K (Dual K W)), HasDim G 2 ∧ perp l ⊆ G ∧ P ∈ G) ↔ ∃! p, p ∈ l ∩ E)) ∧
    ((∀ l E : Set (ℙ K W), HasDim l 1 → HasDim E 2 → (l ∩ E).Nonempty) ∧
      ∃ l E : Set (ℙ K W), HasDim l 1 ∧ HasDim E 2 ∧ ¬ l ⊆ E) ∧
    (∃ l m : Set (ℙ K W), HasDim l 1 ∧ HasDim m 1 ∧ l ≠ m ∧ ¬ ∃ E, HasDim E 2 ∧ l ⊆ E ∧ m ⊆ E) ∧
    ((∀ E F : Set (ℙ K W), HasDim E 2 → HasDim F 2 → E ≠ F →
        ∃! l : Set (ℙ K W), HasDim l 1 ∧ l ⊆ E ∧ l ⊆ F) ∧
      (∀ P Q : ℙ K W, P ≠ Q → ∃! l : Set (ℙ K W), HasDim l 1 ∧ P ∈ l ∧ Q ∈ l) ∧
      ∀ E F : Set (ℙ K W), HasDim E 2 → HasDim F 2 → ∃ P Q : ℙ K (Dual K W), perp E = {P} ∧
        perp F = {Q} ∧ (P ≠ Q ↔ E ≠ F) ∧
        ((∃! m : Set (ℙ K (Dual K W)), HasDim m 1 ∧ P ∈ m ∧ Q ∈ m) ↔
          ∃! l : Set (ℙ K W), HasDim l 1 ∧ l ⊆ E ∧ l ⊆ F)) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have hn : (finrank K W : ℤ) = 3 + 1 := by rw [hW]; norm_num
  have dual : ∀ (F : Set (ℙ K W)) (d : ℤ), HasDim F d → HasDim (perp F) (2 - d) := fun F d h => by
    have := perp_hasDim hn h
    rwa [show (3 : ℤ) - 1 - d = 2 - d by ring] at this
  have plane : ∀ E : Set (ℙ K W), HasDim E 2 → ∃ P : ℙ K (Dual K W), perp E = {P} ∧
      ∀ F, IsProjFlat F → (P ∈ perp F ↔ F ⊆ E) := by
    intro E hE
    obtain ⟨P, hP⟩ := hasDim_zero_iff.1 (by simpa using dual E 2 hE)
    exact ⟨P, hP, fun F hF => by rw [perp_subset_iff hF (isFlat hE), hP, Set.singleton_subset_iff]⟩
  refine ⟨fun l P hl hP => ?_, fun l E hl hE h => ?_, ⟨dual, fun l E hl hE => ?_⟩,
    ⟨fun l E hl hE => meet_of_le hn hl hE (by norm_num), ?_⟩, ?_, fun E F hE hF h => ?_,
    fun P Q => existsUnique_line, fun E F hE hF => ?_⟩
  · obtain ⟨J, hJ⟩ : ∃ J, IsJoin l {P} J := by
      obtain ⟨U, rfl⟩ := (isFlat hl)
      obtain ⟨T, hT⟩ := (isFlat (point_dim P))
      rw [hT]
      exact ⟨_, join_eq U T⟩
    obtain ⟨s, j, hs, hj, h⟩ := dimension_formula hl (point_dim P) hJ
    have h0 : l ∩ {P} = ∅ := by simpa using hP
    rw [h0] at hs
    obtain rfl := hs.unique empty_dim
    obtain rfl : j = 2 := by omega
    refine ⟨J, ⟨hj, hJ.1.2.1, by simpa using hJ.1.2.2⟩, fun E ⟨h1, h2, h3⟩ => ?_⟩
    exact (eq_of_subset hj h1 (hJ.2 ⟨(isFlat h1), h2, by simpa using h3⟩)).symm
  · obtain ⟨p, hp⟩ := hasDim_zero_iff.1 (by simpa using cut hn hl (by norm_num; exact hE) h)
    exact ⟨p, by rw [hp]; rfl, fun q hq => by rw [hp] at hq; exact hq⟩
  · obtain ⟨P, hP, hP'⟩ := plane E hE
    refine ⟨P, hP, by simpa using dual l 1 hl, by rw [hP' l (isFlat hl)], fun p =>
      ⟨by simpa using dual _ 0 (point_dim p), ?_⟩, ?_⟩
    · rw [hP' _ (isFlat (point_dim p)), ← mem_iff_perp (isFlat hl), Set.singleton_subset_iff]
      rfl
    · have h1 := existsUnique_perp hn 0 fun G => perp l ⊆ G ∧ P ∈ G
      norm_num at h1
      rw [h1, existsUnique_point]
      refine existsUnique_congr fun F => and_congr_right fun hF => ?_
      rw [← perp_subset_iff (isFlat hF) (isFlat hl), hP' F (isFlat hF), Set.subset_inter_iff]
  · obtain ⟨l, E, h1, h2, h3⟩ := exists_flats (K := K) 4 hW {0, 1} {1, 2, 3}
    refine ⟨l, E, h1, h2, fun h => ?_⟩
    rw [Set.inter_eq_left.2 h] at h3
    have := h1.unique h3
    revert this
    decide
  · obtain ⟨l, m, h1, h2, h3⟩ := exists_flats (K := K) 4 hW {0, 1} {2, 3}
    have h1 : HasDim l 1 := h1
    have h2 : HasDim m 1 := h2
    have h3 : HasDim (l ∩ m) (-1) := h3
    refine ⟨l, m, h1, h2, ?_, ?_⟩
    · rintro rfl
      rw [Set.inter_self] at h3
      have := h1.unique h3
      omega
    · rintro ⟨E, hE, h4, h5⟩
      -- inside a plane the two lines would meet
      obtain ⟨J, hJ⟩ : ∃ J, IsJoin l m J := by
        obtain ⟨U, rfl⟩ := (isFlat h1)
        obtain ⟨T, rfl⟩ := (isFlat h2)
        exact ⟨_, join_eq U T⟩
      obtain ⟨s, j, hs, ⟨T, rfl, _, hT⟩, h⟩ := dimension_formula h1 h2 hJ
      obtain rfl := hs.unique h3
      obtain ⟨S, rfl, _, hS⟩ := hE
      have h6 := Submodule.finrank_mono (projFlat_subset.1 (hJ.2 ⟨⟨S, rfl⟩, h4, h5⟩))
      omega
  · have h1 : HasDim (E ∩ F) 1 := by
      simpa using cut hn hE (by norm_num; exact hF) fun e => h (eq_of_subset hE hF e)
    exact ⟨E ∩ F, ⟨h1, Set.inter_subset_left, Set.inter_subset_right⟩, fun l ⟨h2, h3, h4⟩ =>
      eq_of_subset h2 h1 (Set.subset_inter h3 h4)⟩
  · obtain ⟨P, hP, hP'⟩ := plane E hE
    obtain ⟨Q, hQ, hQ'⟩ := plane F hF
    refine ⟨P, Q, hP, hQ, not_congr ?_, ?_⟩
    · rw [← Set.singleton_eq_singleton_iff, ← hP, ← hQ]
      exact perp_bijOn.injOn.eq_iff (isFlat hE) (isFlat hF)
    · have h1 := existsUnique_perp hn 1 fun G => P ∈ G ∧ Q ∈ G
      norm_num at h1
      rw [h1]
      refine existsUnique_congr fun l => and_congr_right fun hl => ?_
      rw [hP' l (isFlat hl), hQ' l (isFlat hl)]

/-- `partner-dimensions`, for every projective space of dimension 5 over every field, and flats `F`, `G`
of dimensions 2 and 3 with exactly one common point. The partners have the dimensions `2` and `1`, their
join is the partner of the intersection and has the dimension `4`. The partners have no common point, and
the join of `F` and `G` is the whole space. A flat of dimension `d` becomes one of dimension `5 - 1 - d`.
Such flats exist. -/
theorem partner_dimensions (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (hW : finrank K W = 5 + 1) :
    (∀ (F : Set (ℙ K W)) (d : ℤ), HasDim F d → HasDim (perp F) (5 - 1 - d)) ∧
    (∀ F G : Set (ℙ K W), HasDim F 2 → HasDim G 3 → (∃! p, p ∈ F ∩ G) →
      HasDim (perp F) 2 ∧ HasDim (perp G) 1 ∧
      (∃ J, IsJoin (perp F) (perp G) J) ∧
      (∀ J, IsJoin (perp F) (perp G) J → HasDim J 4 ∧ J = perp (F ∩ G)) ∧
      HasDim (F ∩ G) 0 ∧ perp F ∩ perp G = ∅ ∧ HasDim (perp F ∩ perp G) (-1) ∧
      ∀ J, IsJoin F G J → J = Set.univ) ∧
    ∃ F G : Set (ℙ K W), HasDim F 2 ∧ HasDim G 3 ∧ ∃! p, p ∈ F ∩ G := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have hn : (finrank K W : ℤ) = 5 + 1 := by rw [hW]; norm_num
  refine ⟨fun F d => perp_hasDim hn, fun F G hF hG ⟨p, hp, hu⟩ => ?_, ?_⟩
  · have h0 : HasDim (F ∩ G) 0 := hasDim_zero_iff.2 ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩
    have h1 : HasDim (perp F) 2 := by simpa using perp_hasDim hn hF
    have h2 : HasDim (perp G) 1 := by simpa using perp_hasDim hn hG
    have h3 : HasDim (perp (F ∩ G)) 4 := by simpa using perp_hasDim hn h0
    have h4 := perp_inter (isFlat hF) (isFlat hG)
    have h5 : HasDim (perp F ∩ perp G) (-1) := by
      obtain ⟨s, j, hs, hj, h⟩ := dimension_formula h1 h2 h4
      obtain rfl := hj.unique h3
      rwa [show s = -1 by omega] at hs
    refine ⟨h1, h2, ⟨_, h4⟩, fun J hJ => ?_, h0, empty_of_dim h5, h5, fun J hJ => ?_⟩
    · obtain rfl := hJ.unique h4
      exact ⟨h3, rfl⟩
    · obtain ⟨s, j, hs, ⟨T, rfl, _, hT⟩, h⟩ := dimension_formula hF hG hJ
      obtain rfl := hs.unique h0
      obtain rfl : T = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      ext X
      obtain ⟨x, hx⟩ := IsPt.exists X
      simp [mem_iff hx]
  · obtain ⟨F, G, h1, h2, h3⟩ := exists_flats (K := K) (5 + 1) hW {0, 1, 2} {2, 3, 4, 5}
    have h3 : HasDim (F ∩ G) 0 := h3
    obtain ⟨p, hp⟩ := hasDim_zero_iff.1 h3
    exact ⟨F, G, h1, h2, p, by rw [hp]; rfl, fun q hq => by rw [hp] at hq; exact hq⟩

/-! ### Choose the factors -/

/-- The data of the drill: `O, A, B` are not on a line, the five points are different, and
`o = 2a + a' = 3b + b'` with vectors of the points. -/
def Factors {W : Type*} [AddCommGroup W] [Module ℝ W] (O A B A' B' : ℙ ℝ W) (o a b a' b' : W) :
    Prop :=
  ¬ OnOneLine O A B ∧ [O, A, B, A', B'].Nodup ∧
    (IsPt O o ∧ IsPt A a ∧ IsPt B b ∧ IsPt A' a' ∧ IsPt B' b') ∧
    o = (2 : ℝ) • a + a' ∧ o = (3 : ℝ) • b + b'

/-- `which-common-point`, for every real projective plane. The lines `AB` and `A'B'` are different, and
their only common point is that of `2a - 3b = b' - a'`, a vector that is not zero. The vectors `a` and `b`
are independent. The three other vectors `a - b`, `2a + 3b` and `3a - 2b` are not zero and are
combinations of `a` and `b`, so their points lie on `AB`. But they are no multiples of `2a - 3b` and no
combinations of `a'` and `b'`, so their points do not lie on `A'B'`, and none of them is the common point.
The last part shows that such points and vectors exist. -/
theorem which_common_point :
    (∀ (W : Type*) [AddCommGroup W] [Module ℝ W], finrank ℝ W = 3 →
      ∀ (O A B A' B' : ℙ ℝ W) (o a b a' b' : W), Factors O A B A' B' o a b a' b' →
        (HasDim (ln A B) 1 ∧ HasDim (ln A' B') 1 ∧ ln A B ≠ ln A' B') ∧
        (∃ R, IsPt R ((2 : ℝ) • a - (3 : ℝ) • b) ∧ ln A B ∩ ln A' B' = {R}) ∧
        (2 : ℝ) • a - (3 : ℝ) • b = b' - a' ∧ (2 : ℝ) • a - (3 : ℝ) • b ≠ 0 ∧
        LinearIndependent ℝ ![a, b] ∧
        ∀ w ∈ ({a - b, (2 : ℝ) • a + (3 : ℝ) • b, (3 : ℝ) • a - (2 : ℝ) • b} : Set W),
          w ≠ 0 ∧ w ∈ Submodule.span ℝ {a, b} ∧ w ∉ Submodule.span ℝ {a', b'} ∧
          (∀ c : ℝ, w ≠ c • ((2 : ℝ) • a - (3 : ℝ) • b)) ∧
          ∀ R, IsPt R w → R ∈ ln A B ∧ R ∉ ln A' B') ∧
    ∃ (O A B A' B' : ℙ ℝ (ℝ × ℝ × ℝ)) (o a b a' b' : ℝ × ℝ × ℝ), Factors O A B A' B' o a b a' b' := by
  constructor
  · rintro W _ _ hW O A B A' B' o a b a' b' ⟨hl, hd, ⟨hO, hA, hB, hA', hB'⟩, ea, eb⟩
    have : FiniteDimensional ℝ W := .of_finrank_pos (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hd
    obtain ⟨-, ⟨hAB, -, -⟩, -, hAB'⟩ := hd
    -- `o, a, b` are independent
    have hi : ∀ r s t : ℝ, r • o + s • a + t • b = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
      intro r s t e
      have hr : r = 0 := by
        by_contra hr
        refine hl ⟨ln A B, ln_dim hAB, (mem_ln hO hA hB).2 ⟨-(r⁻¹ * s), -(r⁻¹ * t), ?_⟩,
          left_mem_ln _ _, right_mem_ln _ _⟩
        have h := congrArg (fun x => r⁻¹ • x) e
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul, smul_zero] at h
        linear_combination (norm := module) -h
      subst hr
      rw [zero_smul, zero_add] at e
      exact ⟨rfl, hA.indep hB hAB e⟩
    obtain rfl : a' = o - (2 : ℝ) • a := by rw [ea]; abel
    obtain rfl : b' = o - (3 : ℝ) • b := by rw [eb]; abel
    -- a combination of `a` and `b` that is one of `a'` and `b'` is a multiple of `2a - 3b`
    have key : ∀ x y : ℝ, 3 * x + 2 * y ≠ 0 →
        x • a + y • b ∉ Submodule.span ℝ {o - (2 : ℝ) • a, o - (3 : ℝ) • b} := by
      intro x y hxy h
      obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 h
      obtain ⟨h1, h2, h3⟩ := hi (s + t) (-2 * s - x) (-3 * t - y)
        (by linear_combination (norm := module) e)
      exact hxy (by linarith)
    have h0 : (2 : ℝ) • a - (3 : ℝ) • b ≠ 0 := fun h => by
      have := (hi 0 2 (-3) (by linear_combination (norm := module) h)).2.1
      norm_num at this
    have hR : IsPt (Projectivization.mk ℝ _ h0) ((2 : ℝ) • a - (3 : ℝ) • b) := ⟨h0, rfl⟩
    have hne : ln A B ≠ ln A' B' := by
      intro e
      have h : A' ∈ ln A B := e ▸ left_mem_ln _ _
      obtain ⟨s, t, h⟩ := (mem_ln hA' hA hB).1 h
      have := (hi (-1) (s + 2) t (by linear_combination (norm := module) h)).1
      norm_num at this
    have hmem : Projectivization.mk ℝ _ h0 ∈ ln A B ∩ ln A' B' :=
      ⟨(mem_ln hR hA hB).2 ⟨2, -3, by module⟩, (mem_ln hR hA' hB').2 ⟨-1, 1, by module⟩⟩
    refine ⟨⟨ln_dim hAB, ln_dim hAB', hne⟩, ⟨_, hR, ?_⟩, by abel, h0,
      LinearIndependent.pair_iff.2 fun s t e =>
        (hi 0 s t (by linear_combination (norm := module) e)).2, ?_⟩
    · obtain ⟨X, hX⟩ := meet_point hW (ln_dim hAB) (ln_dim hAB') hne
      rw [hX] at hmem ⊢
      rw [Set.mem_singleton_iff.1 hmem]
    · intro w hw
      obtain ⟨x, y, hxy, rfl⟩ : ∃ x y : ℝ, 3 * x + 2 * y ≠ 0 ∧ x • a + y • b = w := by
        rcases hw with rfl | rfl | rfl
        · exact ⟨1, -1, by norm_num, by module⟩
        · exact ⟨2, 3, by norm_num, by module⟩
        · exact ⟨3, -2, by norm_num, by module⟩
      have hn := key x y hxy
      refine ⟨fun h => hn (h ▸ zero_mem _), Submodule.mem_span_pair.2 ⟨x, y, rfl⟩, hn,
        fun c h => hn (Submodule.mem_span_pair.2 ⟨-c, c, by rw [h]; module⟩), fun R hR =>
        ⟨(mem_ln hR hA hB).2 ⟨x, y, rfl⟩, fun h =>
          hn (Submodule.mem_span_pair.2 ((mem_ln hR hA' hB').1 h))⟩⟩
  · have hO : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ 0 := by simp
    have hA : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ 0 := by simp
    have hB : ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
    have hA' : ((-1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ 0 := by simp
    have hB' : ((1 : ℝ), (-2 : ℝ), (1 : ℝ)) ≠ 0 := by simp
    refine ⟨pt _ _ _ hO, pt _ _ _ hA, pt _ _ _ hB, pt _ _ _ hA', pt _ _ _ hB', (1, 1, 1), (1, 0, 0),
      (0, 1, 0), (-1, 1, 1), (1, -2, 1), ?_, ?_,
      ⟨pt_isPt hO, pt_isPt hA, pt_isPt hB, pt_isPt hA', pt_isPt hB'⟩, by norm_num, by norm_num⟩
    · rintro ⟨l, hl, h1, h2, h3⟩
      have hAB : pt _ _ _ hA ≠ pt _ _ _ hB := by
        rw [Ne, pt_eq_iff]
        rintro ⟨c, h, -, -⟩
        simp at h
      rw [eq_ln hAB hl h2 h3, mem_ln (pt_isPt hO) (pt_isPt hA) (pt_isPt hB)] at h1
      obtain ⟨s, t, h⟩ := h1
      simp at h
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true, pt_eq_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro ⟨c, h1, h2, h3⟩ <;> linarith

/-- Two lines of the plane with coordinates that have the point `R` in common, and are different, have
only this common point. -/
theorem inter_eq_point {K : Type*} [Field K] {A B A' B' R : ℙ K (K × K × K)} (hAB : A ≠ B)
    (hAB' : A' ≠ B') (h : A' ∉ ln A B) (h1 : R ∈ ln A B) (h2 : R ∈ ln A' B') :
    ln A B ∩ ln A' B' = {R} := by
  have hW : finrank K (K × K × K) = 3 := finrank_three
  have hne : ln A B ≠ ln A' B' := fun e => h (by rw [e]; exact left_mem_ln A' B')
  obtain ⟨X, hX⟩ := meet_point hW (ln_dim hAB) (ln_dim hAB') hne
  have h3 : R ∈ ln A B ∩ ln A' B' := ⟨h1, h2⟩
  rw [hX] at h3 ⊢
  rw [Set.mem_singleton_iff.1 h3]

/-- `find-the-axis`. The vector `(2, 1, 1)` of `O` is the sum of vectors of `A` and `A'`, of `B` and `B'`,
of `C` and `C'`. The sides have the common points `R = [2 : -1 : 0]`, `P = [0 : 1 : -1]` and
`Q = [-2 : 0 : 1]`, and no others; the sum of these three vectors is zero. The three points lie on
`x + by + cz = 0` exactly for `b = 2`, `c = 2`. The first two points alone give this, by `2 - b = 0` and
`b - c = 0`. -/
theorem find_the_axis :
    let A : ℙ ℚ (ℚ × ℚ × ℚ) := pt 1 0 0 (by simp)
    let B : ℙ ℚ (ℚ × ℚ × ℚ) := pt 0 1 0 (by simp)
    let C : ℙ ℚ (ℚ × ℚ × ℚ) := pt 0 0 1 (by simp)
    let A' : ℙ ℚ (ℚ × ℚ × ℚ) := pt 0 1 1 (by simp)
    let B' : ℙ ℚ (ℚ × ℚ × ℚ) := pt 2 0 1 (by simp)
    let C' : ℙ ℚ (ℚ × ℚ × ℚ) := pt 2 1 0 (by simp)
    let R : ℙ ℚ (ℚ × ℚ × ℚ) := pt 2 (-1) 0 (by simp)
    let P : ℙ ℚ (ℚ × ℚ × ℚ) := pt 0 1 (-1) (by simp)
    let Q : ℙ ℚ (ℚ × ℚ × ℚ) := pt (-2) 0 1 (by simp)
    (((2, 1, 1) : ℚ × ℚ × ℚ) = (2, 0, 0) + (0, 1, 1) ∧
      ((2, 1, 1) : ℚ × ℚ × ℚ) = (0, 1, 0) + (2, 0, 1) ∧
      ((2, 1, 1) : ℚ × ℚ × ℚ) = (0, 0, 1) + (2, 1, 0) ∧ IsPt A (2, 0, 0)) ∧
    (A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ A' ≠ B' ∧ B' ≠ C' ∧ C' ≠ A') ∧
    ln A B ∩ ln A' B' = {R} ∧ ln B C ∩ ln B' C' = {P} ∧ ln C A ∩ ln C' A' = {Q} ∧
    ((2, -1, 0) + (0, 1, -1) + (-2, 0, 1) : ℚ × ℚ × ℚ) = 0 ∧
    (∀ b c : ℚ, R ∈ line 1 b c ∧ P ∈ line 1 b c ∧ Q ∈ line 1 b c ↔ b = 2 ∧ c = 2) ∧
    ∀ b c : ℚ, (R ∈ line 1 b c ↔ 2 - b = 0) ∧ (P ∈ line 1 b c ↔ b - c = 0) ∧
      (R ∈ line 1 b c ∧ P ∈ line 1 b c ↔ b = 2 ∧ c = 2) := by
  intro A B C A' B' C' R P Q
  have ne : A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ A' ≠ B' ∧ B' ≠ C' ∧ C' ≠ A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Ne, pt_eq_iff] <;> rintro ⟨c, h1, h2, h3⟩ <;>
      simp at h1 h2 h3
  have hR : ∀ b c : ℚ, R ∈ line 1 b c ↔ 2 - b = 0 := fun b c => by
    rw [pt_mem]; constructor <;> intro h <;> linarith
  have hP : ∀ b c : ℚ, P ∈ line 1 b c ↔ b - c = 0 := fun b c => by
    rw [pt_mem]; constructor <;> intro h <;> linarith
  have hQ : ∀ b c : ℚ, Q ∈ line 1 b c ↔ c - 2 = 0 := fun b c => by
    rw [pt_mem]; constructor <;> intro h <;> linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, ne, ?_, ?_, ?_, by norm_num, fun b c => ?_,
    fun b c => ⟨hR b c, hP b c, ?_⟩⟩
  · simpa using (pt_isPt (K := ℚ) (x := 1) (y := 0) (z := 0) (by simp)).smul (c := 2) (by norm_num)
  · refine inter_eq_point ne.1 ne.2.2.2.1 ?_ ?_ ?_ <;>
      rw [mem_ln (pt_isPt _) (pt_isPt _) (pt_isPt _)]
    · rintro ⟨s, t, h⟩
      simp at h
    · exact ⟨2, -1, by norm_num⟩
    · exact ⟨-1, 1, by norm_num⟩
  · refine inter_eq_point ne.2.1 ne.2.2.2.2.1 ?_ ?_ ?_ <;>
      rw [mem_ln (pt_isPt _) (pt_isPt _) (pt_isPt _)]
    · rintro ⟨s, t, h⟩
      simp at h
    · exact ⟨1, -1, by norm_num⟩
    · exact ⟨-1, 1, by norm_num⟩
  · refine inter_eq_point ne.2.2.1 ne.2.2.2.2.2 ?_ ?_ ?_ <;>
      rw [mem_ln (pt_isPt _) (pt_isPt _) (pt_isPt _)]
    · rintro ⟨s, t, h⟩
      simp at h
    · exact ⟨1, -2, by norm_num⟩
    · exact ⟨-1, 1, by norm_num⟩
  · rw [hR, hP, hQ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [hR, hP]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num

/-! ### May one exchange? -/

section Maps
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem pmap_image (T : W ≃ₗ[K] W') (U : Submodule K W) :
    pmap T '' projFlat U = projFlat (U.map T.toLinearMap) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, hw⟩ := IsPt.exists p
    exact (mem_iff (hw.pmap T) _).2 ⟨w, (mem_iff hw U).1 hp, rfl⟩
  · intro hq
    obtain ⟨w', hw'⟩ := IsPt.exists q
    obtain ⟨w, hw, rfl⟩ := (mem_iff hw' _).1 hq
    have h0 : w ≠ 0 := fun h => hw'.1 (by rw [h]; exact T.map_zero)
    have h1 : IsPt (Projectivization.mk K w h0) w := ⟨h0, rfl⟩
    exact ⟨_, (mem_iff h1 U).2 hw, (h1.pmap T).eq hw'⟩

/-- A projective map carries flats to flats of the same dimension, so lines to lines. -/
theorem pmap_dim (T : W ≃ₗ[K] W') {F : Set (ℙ K W)} {d : ℤ} (h : HasDim F d) :
    HasDim (pmap T '' F) d := by
  obtain ⟨U, rfl, _, hU⟩ := h
  rw [pmap_image]
  exact hasDim_projFlat.2 ⟨inferInstance, by rw [← hU, LinearEquiv.finrank_map_eq T U]⟩

/-- Every line has at least three points. -/
theorem three_on_line {l : Set (ℙ K W)} (hl : HasDim l 1) :
    ∃ P Q R, P ∈ l ∧ Q ∈ l ∧ R ∈ l ∧ P ≠ Q ∧ Q ≠ R ∧ R ≠ P := by
  obtain ⟨U, rfl, _, hU⟩ := hl
  obtain ⟨v, w, h, hv, hw⟩ := Arche.Lessons.First.G1Infinity.Lines.exists_pair
    (show finrank K U = 2 by omega)
  have hi := LinearIndependent.pair_iff.1 h
  have h0 : v + w ≠ 0 := fun e => one_ne_zero (hi 1 1 (by simpa using e)).1
  have hP : IsPt (Projectivization.mk K v (h.ne_zero 0)) v := ⟨_, rfl⟩
  have hQ : IsPt (Projectivization.mk K w (h.ne_zero 1)) w := ⟨_, rfl⟩
  have hR : IsPt (Projectivization.mk K (v + w) h0) (v + w) := ⟨_, rfl⟩
  refine ⟨_, _, _, (mem_iff hP U).2 hv, (mem_iff hQ U).2 hw, (mem_iff hR U).2 (U.add_mem hv hw),
    hP.ne hQ hi, hQ.ne hR fun s t e => ?_, hR.ne hP fun s t e => ?_⟩
  · obtain ⟨h1, h2⟩ := hi t (s + t) (by rw [← e]; module)
    exact ⟨by simpa [h1] using h2, h1⟩
  · obtain ⟨h1, h2⟩ := hi (s + t) s (by rw [← e]; module)
    exact ⟨h2, by simpa [h2] using h1⟩

/-- If `M` is on the line `AB` and different from `A` and `B`, the vectors of `A` and `B` can be chosen
such that their sum is a vector of `M`. -/
theorem sum_of {A B M : ℙ K W} (hM : M ∈ ln A B) (hA : M ≠ A) (hB : M ≠ B) :
    ∃ a b, IsPt A a ∧ IsPt B b ∧ IsPt M (a + b) := by
  obtain ⟨a, ha⟩ := IsPt.exists A
  obtain ⟨b, hb⟩ := IsPt.exists B
  obtain ⟨m, hm⟩ := IsPt.exists M
  obtain ⟨s, t, rfl⟩ := (mem_ln hm ha hb).1 hM
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hm
    exact hB (hm.of_smul.eq hb)
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hm
    exact hA (hm.of_smul.eq ha)
  exact ⟨_, _, ha.smul hs, hb.smul ht, hm⟩

/-- Nothing in the plane says which point of a side of a triangle is halfway: a projective map that
leaves the three corners where they are carries any point `M` of the side `AB` to any other `M'`. -/
theorem move_side (hW : finrank K W = 3) {A B C M M' : ℙ K W} (h : ¬ OnOneLine A B C)
    (hM : M ∈ ln A B) (hM' : M' ∈ ln A B) (h1 : M ≠ A) (h2 : M ≠ B) (h3 : M' ≠ A) (h4 : M' ≠ B) :
    ∃ T : W ≃ₗ[K] W, pmap T A = A ∧ pmap T B = B ∧ pmap T C = C ∧ pmap T M = M' := by
  obtain ⟨a, b, ha, hb, hm⟩ := sum_of hM h1 h2
  obtain ⟨a', b', ha', hb', hm'⟩ := sum_of hM' h3 h4
  obtain ⟨c, hc⟩ := IsPt.exists C
  have : Nonempty (Fin 3) := ⟨0⟩
  have indep : ∀ {x y : W}, IsPt A x → IsPt B y → LinearIndependent K ![x, y, c] := by
    intro x y hx hy
    by_contra hn
    obtain ⟨_, ⟨U, hU, rfl⟩, e1, e2, e3⟩ :=
      (BoatInThePainting.onOneLine_iff hW hx hy hc).2 hn
    have : FiniteDimensional K U := .of_finrank_pos (by omega)
    exact h ⟨projFlat U, hasDim_projFlat.2 ⟨inferInstance, by omega⟩,
      (mem_iff hx U).2 ((hx.le_iff U).1 e1), (mem_iff hy U).2 ((hy.le_iff U).1 e2),
      (mem_iff hc U).2 ((hc.le_iff U).1 e3)⟩
  let e := basisOfLinearIndependentOfCardEqFinrank (indep ha hb) (by simp [hW])
  let e' := basisOfLinearIndependentOfCardEqFinrank (indep ha' hb') (by simp [hW])
  let T : W ≃ₗ[K] W := e.equiv e' (Equiv.refl _)
  have hT : ∀ i, T (![a, b, c] i) = ![a', b', c] i := fun i => by
    have h5 : e i = ![a, b, c] i := by simp [e]
    rw [← h5, Basis.equiv_apply]
    simp [e']
  have Ta : T a = a' := hT 0
  have Tb : T b = b' := hT 1
  have Tc : T c = c := hT 2
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact (Ta ▸ ha.pmap T).eq ha'
  · exact (Tb ▸ hb.pmap T).eq hb'
  · exact (Tc ▸ hc.pmap T).eq hc
  · have := hm.pmap T
    rw [map_add, Ta, Tb] at this
    exact this.eq hm'

end Maps

/-- `which-have-a-partner`, for every projective plane over every field.
First, fourth and fifth option: the theorem and its partner, both true. Through two different points
there is exactly one line, and two different lines have exactly one common point. Every line contains
three different points, and three different lines go through every point. There are four points, no three
on a line, and four lines, no three through one point.
Third option: any two lines meet, so the theorem on parallels is false in every projective plane: no line
through a point outside `l` fails to meet `l`.
Second option: points, lines and "lies on" do not say which point of a side is halfway. The projective
maps carry lines to lines, and one that leaves the corners `A, B, C` of a triangle fixed carries any point
of the side `AB` that is no corner to any other. -/
theorem which_have_a_partner (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (hW : finrank K W = 3) :
    ((∀ P Q : ℙ K W, P ≠ Q → ∃! l : Set (ℙ K W), HasDim l 1 ∧ P ∈ l ∧ Q ∈ l) ∧
      ∀ l m : Set (ℙ K W), HasDim l 1 → HasDim m 1 → l ≠ m → ∃! p, p ∈ l ∧ p ∈ m) ∧
    ((∀ T : W ≃ₗ[K] W, Function.Bijective (pmap T) ∧
        ∀ l : Set (ℙ K W), HasDim l 1 → HasDim (pmap T '' l) 1) ∧
      ∀ A B C M M' : ℙ K W, ¬ OnOneLine A B C → M ∈ ln A B → M' ∈ ln A B → M ≠ A → M ≠ B →
        M' ≠ A → M' ≠ B →
        ∃ T : W ≃ₗ[K] W, pmap T A = A ∧ pmap T B = B ∧ pmap T C = C ∧ pmap T M = M') ∧
    ((∀ l m : Set (ℙ K W), HasDim l 1 → HasDim m 1 → (l ∩ m).Nonempty) ∧
      ∀ (l : Set (ℙ K W)) (P : ℙ K W), HasDim l 1 → P ∉ l →
        ¬ ∃ m : Set (ℙ K W), HasDim m 1 ∧ P ∈ m ∧ l ∩ m = ∅) ∧
    ((∀ l : Set (ℙ K W), HasDim l 1 → ∃ P Q R, P ∈ l ∧ Q ∈ l ∧ R ∈ l ∧ P ≠ Q ∧ Q ≠ R ∧ R ≠ P) ∧
      ∀ P : ℙ K W, ∃ l m k : Set (ℙ K W), (HasDim l 1 ∧ HasDim m 1 ∧ HasDim k 1) ∧
        (P ∈ l ∧ P ∈ m ∧ P ∈ k) ∧ l ≠ m ∧ m ≠ k ∧ k ≠ l) ∧
    ((∃ A B C D : ℙ K W, NoThreePoints A B C D) ∧
      ∃ a b c d : Set (ℙ K W), NoThreeLines a b c d) := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have meet : ∀ l m : Set (ℙ K W), HasDim l 1 → HasDim m 1 → (l ∩ m).Nonempty := fun l m hl hm =>
    meet_of_le (n := 2) (by rw [hW]; norm_num) hl hm (by norm_num)
  refine ⟨⟨fun P Q => existsUnique_line, fun l m hl hm h => ?_⟩,
    ⟨fun T => ⟨⟨pmap_injective T, fun q => ?_⟩, fun l => pmap_dim T⟩,
      fun A B C M M' h hM hM' h1 h2 h3 h4 => move_side hW h hM hM' h1 h2 h3 h4⟩,
    ⟨meet, ?_⟩, ⟨fun l => three_on_line, fun P => ?_⟩, four_points hW, four_lines hW⟩
  · obtain ⟨p, hp⟩ := meet_point hW hl hm h
    obtain ⟨h1, h2⟩ := Set.eq_singleton_iff_unique_mem.1 hp
    exact ⟨p, h1, h2⟩
  · obtain ⟨w, hw⟩ := IsPt.exists q
    have h0 : T.symm w ≠ 0 := by simpa using hw.1
    have h1 : IsPt (Projectivization.mk K (T.symm w) h0) (T.symm w) := ⟨h0, rfl⟩
    have h2 := h1.pmap T
    rw [T.apply_symm_apply] at h2
    exact ⟨_, h2.eq hw⟩
  · rintro l P hl - ⟨m, hm, -, h⟩
    exact (meet l m hl hm).ne_empty h
  · -- three points on the line of the plane of lines
    obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6⟩ := three_on_line (perp_point_dim hW P)
    obtain ⟨a, ha, hA, hA'⟩ := point_as_line hW A
    obtain ⟨b, hb, hB, hB'⟩ := point_as_line hW B
    obtain ⟨c, hc, hC, hC'⟩ := point_as_line hW C
    rw [hA' _ (isFlat (point_dim P)), Set.singleton_subset_iff] at h1
    rw [hB' _ (isFlat (point_dim P)), Set.singleton_subset_iff] at h2
    rw [hC' _ (isFlat (point_dim P)), Set.singleton_subset_iff] at h3
    refine ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨h1, h2, h3⟩, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact h4 (Set.singleton_injective (hA.symm.trans hB))
    · exact h5 (Set.singleton_injective (hB.symm.trans hC))
    · exact h6 (Set.singleton_injective (hC.symm.trans hA))

/-- The linear map `(x, y, z) ↦ (2x, y, z)`. -/
noncomputable def stretch : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero).prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ))

theorem stretch_apply (x y z : ℝ) : stretch (x, y, z) = (2 * x, y, z) := by
  simp [stretch]

/-- `how-a-line-moves`. The map `[x : y : z] ↦ [2x : y : z]` carries lines to lines. The image of
`x + y + z = 0` is `x + 2y + 2z = 0`, that is, `x/2 + y + z = 0`, and none of the three other lines. The
point `[1 : -1 : 0]` goes to `[2 : -1 : 0]`, which is on `x + 2y + 2z = 0`, but not on `2x + y + z = 0` or
`x + y + z = 0`; the point `[1 : 0 : -1]` goes to `[2 : 0 : -1]`, which is not on `2x + 2y + z = 0`. -/
theorem how_a_line_moves :
    let f : ℙ ℝ (ℝ × ℝ × ℝ) → ℙ ℝ (ℝ × ℝ × ℝ) := pmap stretch
    (∀ (x y z : ℝ) (h : (x, y, z) ≠ 0) (h' : (2 * x, y, z) ≠ 0), f (pt x y z h) = pt (2 * x) y z h') ∧
    (∀ l, HasDim l 1 → HasDim (f '' l) 1) ∧
    HasDim (line (1 : ℝ) 1 1) 1 ∧
    f '' line 1 1 1 = line 1 2 2 ∧ line (1 : ℝ) 2 2 = line (1 / 2) 1 1 ∧
    f '' line 1 1 1 ≠ line 2 1 1 ∧ f '' line 1 1 1 ≠ line 1 1 1 ∧ f '' line 1 1 1 ≠ line 2 2 1 ∧
    (pt 1 (-1) 0 (by simp) ∈ line (1 : ℝ) 1 1 ∧
      f (pt 1 (-1) 0 (by simp)) = pt 2 (-1) 0 (by simp) ∧
      pt 2 (-1) 0 (by simp) ∈ line (1 : ℝ) 2 2 ∧ pt 2 (-1) 0 (by simp) ∉ line (2 : ℝ) 1 1 ∧
      pt 2 (-1) 0 (by simp) ∉ line (1 : ℝ) 1 1) ∧
    (pt 1 0 (-1) (by simp) ∈ line (1 : ℝ) 1 1 ∧
      f (pt 1 0 (-1) (by simp)) = pt 2 0 (-1) (by simp) ∧
      pt 2 0 (-1) (by simp) ∉ line (2 : ℝ) 2 1) := by
  intro f
  have hf : ∀ (x y z : ℝ) (h : (x, y, z) ≠ 0) (h' : (2 * x, y, z) ≠ 0),
      f (pt x y z h) = pt (2 * x) y z h' := fun x y z h h' => by
    have h1 := (pt_isPt h).pmap stretch
    rw [stretch_apply] at h1
    exact h1.eq (pt_isPt h')
  have e1 : f (pt 1 (-1) 0 (by simp)) = pt 2 (-1) 0 (by simp) := by
    rw [hf _ _ _ _ (by simp)]
    simp
  have e2 : f (pt 1 0 (-1) (by simp)) = pt 2 0 (-1) (by simp) := by
    rw [hf _ _ _ _ (by simp)]
    simp
  have m1 : pt 1 (-1) 0 (by simp) ∈ line (1 : ℝ) 1 1 := by rw [pt_mem]; norm_num
  have m2 : pt 1 0 (-1) (by simp) ∈ line (1 : ℝ) 1 1 := by rw [pt_mem]; norm_num
  have n1 : pt 2 (-1) 0 (by simp) ∉ line (2 : ℝ) 1 1 := by rw [pt_mem]; norm_num
  have n2 : pt 2 (-1) 0 (by simp) ∉ line (1 : ℝ) 1 1 := by rw [pt_mem]; norm_num
  have n3 : pt 2 0 (-1) (by simp) ∉ line (2 : ℝ) 2 1 := by rw [pt_mem]; norm_num
  refine ⟨hf, fun l => pmap_dim stretch, line_dim (by simp), ?_, ?_, fun h => n1 ?_, fun h => n2 ?_,
    fun h => n3 ?_, ⟨m1, e1, by rw [pt_mem]; norm_num, n1, n2⟩, m2, e2, n3⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, y, z, hn, rfl⟩ := exists_pt p
      rw [pt_mem] at hp
      have h' : (2 * x, y, z) ≠ 0 := fun h => hn (by simpa using h)
      rw [hf x y z hn h', pt_mem]
      linarith
    · intro hq
      obtain ⟨x, y, z, hn, rfl⟩ := exists_pt q
      rw [pt_mem] at hq
      have h' : (x / 2, y, z) ≠ 0 := fun h => hn (by simpa using h)
      refine ⟨pt (x / 2) y z h', by rw [pt_mem]; linarith, ?_⟩
      have e : 2 * (x / 2) = x := by ring
      rw [hf _ _ _ h' (by rwa [e])]
      simp only [e]
  · ext q
    obtain ⟨x, y, z, hn, rfl⟩ := exists_pt q
    rw [pt_mem, pt_mem]
    constructor <;> intro h <;> linarith
  · rw [← h, ← e1]; exact ⟨_, m1, rfl⟩
  · rw [← h, ← e1]; exact ⟨_, m1, rfl⟩
  · rw [← h, ← e2]; exact ⟨_, m2, rfl⟩

end Arche.Drills.Items.OffThePaper
