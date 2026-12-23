import Arche.Lessons.Forms.Inertia
import Arche.Lessons.Forms.Diagonal

/-!
# Lines on quadrics

Certificate for `geo.conics.ruled.proof`. A line lies in the surface `⟨X, X⟩ = c` exactly when
its direction is orthogonal to the point and has length zero. The signs of the form on the
plane orthogonal to the point come from the law of inertia.
-/

namespace Arche.Lessons.Conics.Ruled

open Module Arche.Lessons.Forms

/-- The space `ℝ³`. -/
abbrev Space := Fin 3 → ℝ

/-- The lines that lie in the set `S`: affine subspaces of dimension one. -/
def linesIn (S : Set Space) : Set (AffineSubspace ℝ Space) :=
  {L | finrank ℝ L.direction = 1 ∧ (L : Set Space) ⊆ S}

/-- The lines through `P` that lie in the set `S`. -/
def linesThrough (S : Set Space) (P : Space) : Set (AffineSubspace ℝ Space) :=
  {L | L ∈ linesIn S ∧ P ∈ L}

/-- A line through `P` is `P + ℝV` with `V ≠ 0`. -/
theorem line_eq {L : AffineSubspace ℝ Space} (hL : finrank ℝ L.direction = 1) {P : Space}
    (hP : P ∈ L) : ∃ V : Space, V ≠ 0 ∧ L = AffineSubspace.mk' P (ℝ ∙ V) := by
  obtain ⟨V, hV, h⟩ := finrank_eq_one_iff'.1 hL
  refine ⟨V, fun h0 => hV (Subtype.ext h0), ?_⟩
  have hd : L.direction = ℝ ∙ (V : Space) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := h ⟨w, hw⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact V.2
  rw [← hd, AffineSubspace.mk'_eq hP]

/-- The points of the line `P + ℝV`. -/
theorem line_subset (S : Set Space) (P V : Space) :
    ((AffineSubspace.mk' P (ℝ ∙ V) : AffineSubspace ℝ Space) : Set Space) ⊆ S ↔
      ∀ t : ℝ, P + t • V ∈ S := by
  constructor
  · intro h t
    apply h
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.mem_span_singleton.2 ⟨t, rfl⟩
  · intro h X hX
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hX
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hX
    have := h t
    rwa [ht, add_sub_cancel] at this

/-- If the directions of the lines through `P` are the multiples of two independent vectors,
there are exactly two such lines. -/
theorem two_lines {S : Set Space} {P V W : Space} (hV : V ≠ 0) (hW : W ≠ 0)
    (hVW : V ∉ ℝ ∙ W)
    (h : ∀ U : Space, U ≠ 0 → ((∀ t : ℝ, P + t • U ∈ S) ↔ U ∈ ℝ ∙ V ∨ U ∈ ℝ ∙ W)) :
    linesThrough S P = {AffineSubspace.mk' P (ℝ ∙ V), AffineSubspace.mk' P (ℝ ∙ W)} ∧
      (linesThrough S P).ncard = 2 := by
  have e : linesThrough S P =
      {AffineSubspace.mk' P (ℝ ∙ V), AffineSubspace.mk' P (ℝ ∙ W)} := by
    ext L
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨U, hU, rfl⟩ := line_eq h1 h3
      have span {X : Space} (hX : U ∈ ℝ ∙ X) : (ℝ ∙ U) = ℝ ∙ X := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
        have hc : c ≠ 0 := by rintro rfl; simp at hU
        exact Submodule.span_singleton_smul_eq hc.isUnit X
      rcases (h U hU).1 ((line_subset S P U).1 h2) with hX | hX
      · left; rw [span hX]
      · right; rw [Set.mem_singleton_iff, span hX]
    · have mem {X : Space} (hX : X ≠ 0) (h' : X ∈ ℝ ∙ V ∨ X ∈ ℝ ∙ W) :
          AffineSubspace.mk' P (ℝ ∙ X) ∈ linesThrough S P :=
        ⟨⟨by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hX,
          (line_subset S P X).2 ((h X hX).2 h')⟩, AffineSubspace.self_mem_mk' _ _⟩
      rintro (rfl | rfl)
      · exact mem hV (.inl (Submodule.mem_span_singleton_self V))
      · exact mem hW (.inr (Submodule.mem_span_singleton_self W))
  refine ⟨e, ?_⟩
  rw [e, Set.ncard_pair]
  intro h'
  have h'' := congrArg AffineSubspace.direction h'
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at h''
  exact hVW (h'' ▸ Submodule.mem_span_singleton_self V)

/-- If no direction is possible at any point, the set contains no line. -/
theorem no_lines {S : Set Space}
    (h : ∀ P ∈ S, ∀ V : Space, V ≠ 0 → ¬ ∀ t : ℝ, P + t • V ∈ S) : linesIn S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro L ⟨h1, h2⟩
  have hne : (L : Set Space).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    rw [AffineSubspace.coe_eq_bot_iff] at h0
    rw [h0, AffineSubspace.direction_bot, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hne
  obtain ⟨V, hV, rfl⟩ := line_eq h1 hP
  exact h P (h2 hP) V hV ((line_subset S P V).1 h2)

section form

variable (b : LinearMap.BilinForm ℝ Space) (sym : ∀ x y, b x y = b y x)
include sym

/-- Step 1. The line `P + ℝV` lies in `⟨X, X⟩ = c` exactly when `⟨P, V⟩ = 0` and
`⟨V, V⟩ = 0`. -/
theorem step_one {c : ℝ} {P : Space} (hP : b P P = c) (V : Space) :
    (∀ t : ℝ, b (P + t • V) (P + t • V) = c) ↔ b P V = 0 ∧ b V V = 0 := by
  have expand (t : ℝ) : b (P + t • V) (P + t • V) = c + 2 * t * b P V + t ^ 2 * b V V := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hP, sym V P]
    ring
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    rw [expand] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ t
    rw [expand, h1, h2]; ring

omit sym in
/-- The form in a basis of orthogonal vectors. -/
theorem diagonal_basis {n : ℕ} (a : Basis (Fin n) ℝ Space)
    (h : ∀ i j, i ≠ j → b (a i) (a j) = 0) (x : Space) :
    b x x = ∑ i, b (a i) (a i) * a.repr x i ^ 2 := by
  conv_lhs => rw [← a.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ ne; simp [h j i ne]
  · simp

/-- Steps 2 and 3, the common part. If `⟨P, P⟩ ≠ 0`, the space is the direct sum of `ℝP` and
the plane `P^⊥`, and this plane has a basis `u, v` of orthogonal vectors. The numbers of signs
of `⟨P, P⟩, ⟨u, u⟩, ⟨v, v⟩` are those of the coefficients `e` of the form in the standard
coordinates. -/
theorem split_signs {P : Space} (hP : b P P ≠ 0) (e : Fin 3 → ℝ)
    (he : ∀ x, b x x = ∑ i, e i * x i ^ 2) :
    ∃ u v : Space, b P u = 0 ∧ b P v = 0 ∧ b u v = 0 ∧ LinearIndependent ℝ ![u, v] ∧
      (∀ V, b P V = 0 → ∃ x y : ℝ, V = x • u + y • v) ∧
      (Inertia.pos ![b P P, b u u, b v v]).card = (Inertia.pos e).card ∧
      (Inertia.negs ![b P P, b u u, b v v]).card = (Inertia.negs e).card := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  let U := ℝ ∙ P
  have mem : P ∈ U := Submodule.mem_span_singleton_self P
  have reg : Basics.regular b U := by
    intro x hx h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have z := h P mem
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hP, or_false] at z
    rw [z, zero_smul]
  let W := Basics.perp b U
  have split : IsCompl U W := (Basics.splitSpace b U reg).1
  have memW (x : Space) : x ∈ W ↔ b P x = 0 := by
    constructor
    · intro h; rw [sym]; exact h P mem
    · intro h y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, sym, h, smul_zero]
  have dim : finrank ℝ W = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl split
    rw [finrank_span_singleton hP0, finrank_fin_fun] at h
    omega
  obtain ⟨a', ha', -⟩ := Diagonal.orthogonal (K := ℝ) two_ne_zero (b.restrict W)
    (fun x y => sym x y)
  let a : Basis (Fin 2) ℝ W := a'.reindex (finCongr dim)
  have ha : ∀ i j, i ≠ j → b (a i) (a j) = 0 := fun i j hij => by
    simpa [a] using ha' _ _ ((finCongr dim).symm.injective.ne hij)
  -- the point and the basis of the plane form a basis of the space
  let c : Basis (Fin 3) ℝ Space := Basis.mkFinCons P a
    (by
      intro t x hx h
      have h' := congrArg (b P) h
      rw [map_add, map_smul, (memW x).1 hx, add_zero, map_zero, smul_eq_mul] at h'
      exact (mul_eq_zero.1 h').resolve_right hP)
    (by
      intro z
      refine ⟨-(b P z / b P P), (memW _).2 ?_⟩
      rw [map_add, map_smul, smul_eq_mul]
      field_simp
      ring)
  have c0 : c 0 = P := by simp [c]
  have c1 : c 1 = a 0 := by
    have : c (Fin.succ 0) = a 0 := by simp [c]
    exact this
  have c2 : c 2 = a 1 := by
    have : c (Fin.succ 1) = a 1 := by
      rw [Basis.coe_mkFinCons, Fin.cons_succ]; rfl
    exact this
  have hu : b P (a 0) = 0 := (memW _).1 (a 0).2
  have hv : b P (a 1) = 0 := (memW _).1 (a 1).2
  have huv : b (a 0) (a 1) = 0 := ha 0 1 (by decide)
  have orth : ∀ i j, i ≠ j → b (c i) (c j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [c0, c1, c2, hu, hv, huv, sym _ P, sym (a 1 : Space) (a 0)]
  have coef : (fun i => b (c i) (c i)) = ![b P P, b (a 0) (a 0), b (a 1) (a 1)] := by
    funext i; fin_cases i <;> simp [c0, c1, c2]
  have inert := Inertia.inertia c (fun x => b x x) (fun i => b (c i) (c i))
    (diagonal_basis b c orth) (Pi.basisFun ℝ (Fin 3)) e (by simpa using he)
  rw [coef] at inert
  refine ⟨a 0, a 1, hu, hv, huv, ?_, ?_, inert.2.1, inert.2.2.1⟩
  · have h := a.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    convert h using 1
    funext i; fin_cases i <;> rfl
  · intro V hV
    have h := congrArg Subtype.val (a.sum_repr ⟨V, (memW V).2 hV⟩)
    rw [Fin.sum_univ_two] at h
    exact ⟨_, _, h.symm⟩

end form

/-- The form `xx' + yy' - zz'`. -/
noncomputable def lorentz : LinearMap.BilinForm ℝ Space :=
  Matrix.toBilin' (Matrix.diagonal ![1, 1, -1])

theorem lorentz_apply (x y : Space) : lorentz x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := by
  simp [lorentz, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_three]
  ring

theorem lorentz_symm (x y : Space) : lorentz x y = lorentz y x := by
  rw [lorentz_apply, lorentz_apply]; ring

theorem lorentz_sq (x : Space) : lorentz x x = ∑ i, (![1, 1, -1] : Fin 3 → ℝ) i * x i ^ 2 := by
  rw [lorentz_apply, Fin.sum_univ_three]; simp; ring

/-- The number of positive coefficients of three. -/
theorem card_pos (x y z : ℝ) : (Inertia.pos ![x, y, z]).card =
    (if 0 < x then 1 else 0) + (if 0 < y then 1 else 0) + (if 0 < z then 1 else 0) := by
  rw [Inertia.pos, Finset.card_filter, Fin.sum_univ_three]; rfl

/-- The number of negative coefficients of three. -/
theorem card_negs (x y z : ℝ) : (Inertia.negs ![x, y, z]).card =
    (if x < 0 then 1 else 0) + (if y < 0 then 1 else 0) + (if z < 0 then 1 else 0) := by
  rw [Inertia.negs, Finset.card_filter, Fin.sum_univ_three]; rfl

/-- The hyperboloid of one sheet. -/
def oneSheet : Set Space := {X | X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 = 1}
/-- The hyperboloid of two sheets. -/
def twoSheets : Set Space := {X | X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 = -1}
/-- The sphere. -/
def sphere : Set Space := {X | X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = 1}
/-- The paraboloid `z = x² - εy²`: hyperbolic for `ε = 1`, elliptic for `ε = -1`. -/
def paraboloid (ε : ℝ) : Set Space := {X | X 2 = X 0 ^ 2 - ε * X 1 ^ 2}

/-- Step 2, the zeros of `d x² + d' y²` with `d > 0 > d'` on a plane are two lines. -/
theorem isotropic_directions (b : LinearMap.BilinForm ℝ Space) (sym : ∀ x y, b x y = b y x)
    {u v : Space} (huv : b u v = 0) (li : LinearIndependent ℝ ![u, v]) (hu : 0 < b u u)
    (hv : b v v < 0) : ∃ V W : Space, V ≠ 0 ∧ W ≠ 0 ∧ V ∉ (ℝ ∙ W) ∧
      (∃ x y : ℝ, V = x • u + y • v) ∧ (∃ x y : ℝ, W = x • u + y • v) ∧
      ∀ x y : ℝ, b (x • u + y • v) (x • u + y • v) = 0 ↔
        x • u + y • v ∈ (ℝ ∙ V) ∨ x • u + y • v ∈ (ℝ ∙ W) := by
  -- coordinates with the form `ξ² - η²`
  set r := √(b u u) with hr
  set s := √(-b v v) with hs
  have r0 : 0 < r := Real.sqrt_pos.2 hu
  have s0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = b u u := Real.sq_sqrt hu.le
  have s2 : s ^ 2 = -b v v := Real.sq_sqrt (by linarith)
  have ind := LinearIndependent.pair_iff.1 li
  have value (x y : ℝ) : b (x • u + y • v) (x • u + y • v) = (r * x) ^ 2 - (s * y) ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huv, sym v u]
    rw [mul_pow, mul_pow, r2, s2]; ring
  have inj {x y x' y' : ℝ} (h : x • u + y • v = x' • u + y' • v) : x = x' ∧ y = y' := by
    have := ind (x - x') (y - y') (by rw [sub_smul, sub_smul]; linear_combination (exp := 1) h)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  have mem (σ x y : ℝ) : x • u + y • v ∈ (ℝ ∙ (r⁻¹ • u + (σ * s⁻¹) • v)) ↔
      s * y = σ * (r * x) := by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      rw [smul_add, smul_smul, smul_smul] at hc
      obtain ⟨rfl, rfl⟩ := inj hc
      field_simp
    · intro h
      refine ⟨r * x, ?_⟩
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      · field_simp
      · have : y = s⁻¹ * (σ * (r * x)) := by rw [← h]; field_simp
        rw [this]; ring
  have ne (σ : ℝ) : r⁻¹ • u + (σ * s⁻¹) • v ≠ 0 := fun h =>
    (inv_pos.2 r0).ne' (ind _ _ h).1
  refine ⟨r⁻¹ • u + (1 * s⁻¹) • v, r⁻¹ • u + (-1 * s⁻¹) • v, ne 1, ne (-1), ?_, ⟨_, _, rfl⟩,
    ⟨_, _, rfl⟩, ?_⟩
  · rw [mem]; field_simp; norm_num
  · intro x y
    rw [value, mem, mem, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith

/-- Step 2. Exactly two lines through each point of the hyperboloid of one sheet. -/
theorem step_two {P : Space} (hP : P ∈ oneSheet) : (linesThrough oneSheet P).ncard = 2 := by
  have surf (X : Space) : X ∈ oneSheet ↔ lorentz X X = 1 := by
    rw [lorentz_apply]; simp only [oneSheet, Set.mem_ofPred_eq, sq]
  have hP1 : lorentz P P = 1 := (surf P).1 hP
  obtain ⟨u, v, hu, hv, huv, li, gen, hp, hn⟩ :=
    split_signs lorentz lorentz_symm (by rw [hP1]; exact one_ne_zero) _ lorentz_sq
  rw [hP1, card_pos, card_pos] at hp
  rw [hP1, card_negs, card_negs] at hn
  -- `P` takes one plus sign, so one plus and one minus sign remain
  have signs : (0 < lorentz u u ∧ lorentz v v < 0) ∨ (0 < lorentz v v ∧ lorentz u u < 0) := by
    norm_num at hp hn
    split_ifs at hp hn <;> first | omega | (exfalso; linarith) | tauto
  have key : ∃ V W : Space, V ≠ 0 ∧ W ≠ 0 ∧ V ∉ (ℝ ∙ W) ∧ lorentz P V = 0 ∧ lorentz P W = 0 ∧
      ∀ x y : ℝ, lorentz (x • u + y • v) (x • u + y • v) = 0 ↔
        x • u + y • v ∈ (ℝ ∙ V) ∨ x • u + y • v ∈ (ℝ ∙ W) := by
    have plane (x y : ℝ) : lorentz P (x • u + y • v) = 0 := by
      rw [map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero, add_zero]
    rcases signs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨V, W, h3, h4, h5, ⟨_, _, h6⟩, ⟨_, _, h7⟩, h8⟩ :=
        isotropic_directions lorentz lorentz_symm huv li h1 h2
      exact ⟨V, W, h3, h4, h5, h6 ▸ plane _ _, h7 ▸ plane _ _, h8⟩
    · obtain ⟨V, W, h3, h4, h5, ⟨_, _, h6⟩, ⟨_, _, h7⟩, h8⟩ :=
        isotropic_directions lorentz lorentz_symm (by rw [lorentz_symm]; exact huv)
          (LinearIndependent.pair_symm_iff.1 li) h1 h2
      exact ⟨V, W, h3, h4, h5, by rw [h6, add_comm]; exact plane _ _,
        by rw [h7, add_comm]; exact plane _ _, fun x y => by rw [add_comm]; exact h8 y x⟩
  obtain ⟨V, W, hV, hW, hVW, pV, pW, h⟩ := key
  refine (two_lines (S := oneSheet) (P := P) hV hW hVW fun X _ => ?_).2
  simp only [surf]
  rw [step_one lorentz lorentz_symm hP1]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, rfl⟩ := gen X h1
    exact (h x y).1 h2
  · intro h1
    have h2 : lorentz P X = 0 := by
      rcases h1 with h1 | h1 <;> obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
      · rw [map_smul, pV, smul_zero]
      · rw [map_smul, pW, smul_zero]
    obtain ⟨x, y, rfl⟩ := gen X h2
    exact ⟨h2, (h x y).2 h1⟩

/-- Step 3, first case. `P` takes the only minus sign, so the form is positive definite on the
plane `P^⊥`, and the hyperboloid of two sheets contains no line. -/
theorem step_three_hyperboloid : linesIn twoSheets = ∅ := by
  have surf (X : Space) : X ∈ twoSheets ↔ lorentz X X = -1 := by
    rw [lorentz_apply]; simp only [twoSheets, Set.mem_ofPred_eq, sq]
  refine no_lines fun P hP V hV hall => ?_
  have hP1 : lorentz P P = -1 := (surf P).1 hP
  simp only [surf] at hall
  obtain ⟨h1, h2⟩ := (step_one lorentz lorentz_symm hP1 V).1 hall
  obtain ⟨u, v, hu, hv, huv, li, gen, hp, hn⟩ :=
    split_signs lorentz lorentz_symm (by rw [hP1]; norm_num) _ lorentz_sq
  rw [hP1, card_pos, card_pos] at hp
  have signs : 0 < lorentz u u ∧ 0 < lorentz v v := by
    norm_num at hp
    split_ifs at hp <;> first | omega | tauto
  obtain ⟨x, y, rfl⟩ := gen V h1
  have value : lorentz (x • u + y • v) (x • u + y • v) =
      x ^ 2 * lorentz u u + y ^ 2 * lorentz v v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huv, lorentz_symm v u]
    ring
  rw [value] at h2
  have hx := mul_nonneg (sq_nonneg x) signs.1.le
  have hy := mul_nonneg (sq_nonneg y) signs.2.le
  have x0 : x = 0 := by
    have : x ^ 2 * lorentz u u = 0 := by linarith
    simpa [signs.1.ne'] using this
  have y0 : y = 0 := by
    have : y ^ 2 * lorentz v v = 0 := by linarith
    simpa [signs.2.ne'] using this
  exact hV (by rw [x0, y0, zero_smul, zero_smul, add_zero])

/-- The standard scalar product. -/
noncomputable def standard : LinearMap.BilinForm ℝ Space := Matrix.toBilin' 1

theorem standard_apply (x y : Space) : standard x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [standard, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_three]

/-- Step 3, second case. The form of the sphere is positive definite on the whole space. -/
theorem step_three_sphere : linesIn sphere = ∅ := by
  have surf (X : Space) : X ∈ sphere ↔ standard X X = 1 := by
    rw [standard_apply]; simp only [sphere, Set.mem_ofPred_eq, sq]
  refine no_lines fun P hP V hV hall => ?_
  simp only [surf] at hall
  have h2 := ((step_one standard (fun x y => by rw [standard_apply, standard_apply]; ring)
    ((surf P).1 hP) V).1 hall).2
  rw [standard_apply] at h2
  have n0 := mul_self_nonneg (V 0)
  have n1 := mul_self_nonneg (V 1)
  have n2 := mul_self_nonneg (V 2)
  apply hV
  funext i
  fin_cases i
  · exact mul_self_eq_zero.1 (by linarith : V 0 * V 0 = 0)
  · exact mul_self_eq_zero.1 (by linarith : V 1 * V 1 = 0)
  · exact mul_self_eq_zero.1 (by linarith : V 2 * V 2 = 0)

/-- Step 4, the condition on a direction `(a, b, c)` at a point of `z = x² - εy²`. -/
theorem step_four {ε : ℝ} {P : Space} (hP : P ∈ paraboloid ε) (V : Space) :
    (∀ t : ℝ, P + t • V ∈ paraboloid ε) ↔
      V 0 ^ 2 = ε * V 1 ^ 2 ∧ V 2 = 2 * (P 0 * V 0 - ε * P 1 * V 1) := by
  have hP' : P 2 = P 0 ^ 2 - ε * P 1 ^ 2 := hP
  have expand (t : ℝ) : P + t • V ∈ paraboloid ε ↔
      t * V 2 = 2 * t * (P 0 * V 0 - ε * P 1 * V 1) + t ^ 2 * (V 0 ^ 2 - ε * V 1 ^ 2) := by
    change P 2 + t * V 2 = (P 0 + t * V 0) ^ 2 - ε * (P 1 + t * V 1) ^ 2 ↔ _
    rw [hP']
    constructor <;> intro h <;> linear_combination h
  simp only [expand]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ t
    rw [h1, h2]; ring

/-- Step 4, `ε = 1`. Exactly two lines through each point of `z = x² - y²`. -/
theorem step_four_hyperbolic {P : Space} (hP : P ∈ paraboloid 1) :
    (linesThrough (paraboloid 1) P).ncard = 2 := by
  refine (two_lines (V := ![1, 1, 2 * (P 0 - P 1)]) (W := ![1, -1, 2 * (P 0 + P 1)])
    (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 0) ?_
    fun U _ => ?_).2
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h0 : c * 1 = 1 := congrFun hc 0
    have h1 : c * -1 = 1 := congrFun hc 1
    linarith
  · have mem (σ : ℝ) : U ∈ (ℝ ∙ (![1, σ, 2 * (P 0 - σ * P 1)] : Space)) ↔
        U 1 = σ * U 0 ∧ U 2 = 2 * (P 0 - σ * P 1) * U 0 := by
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        simp [mul_comm]
      · rintro ⟨h1, h2⟩
        refine ⟨U 0, ?_⟩
        funext i
        fin_cases i
        · exact mul_one _
        · exact (mul_comm _ _).trans h1.symm
        · exact (mul_comm _ _).trans h2.symm
    have m1 := mem 1
    have m2 := mem (-1)
    rw [one_mul, one_mul] at m1
    rw [neg_one_mul, neg_one_mul, sub_neg_eq_add] at m2
    rw [step_four hP, m1, m2, one_mul, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · left; exact ⟨h1.symm, by rw [h2, h1]; ring⟩
      · right; exact ⟨by linarith, by rw [h2, h1]; ring⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨.inl h1.symm, by rw [h2, h1]; ring⟩
      · exact ⟨.inr (by linarith), by rw [h2, h1]; ring⟩

/-- Step 4, `ε = -1`. The paraboloid `z = x² + y²` contains no line. -/
theorem step_four_elliptic : linesIn (paraboloid (-1)) = ∅ := by
  refine no_lines fun P hP V hV hall => ?_
  obtain ⟨h1, h2⟩ := (step_four hP V).1 hall
  have a0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
  have b0 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
  apply hV
  funext i
  fin_cases i
  · exact a0
  · exact b0
  · change V 2 = 0; rw [h2, a0, b0]; ring

/-- An affine bijection sends the lines in `S` through `P` to the lines in its image. -/
theorem transport (e : Space ≃ᵃ[ℝ] Space) (S : Set Space) :
    (∀ P, (linesThrough (e '' S) (e P)).ncard = (linesThrough S P).ncard) ∧
      (linesIn S = ∅ → linesIn (e '' S) = ∅) := by
  have fwd (f : Space ≃ᵃ[ℝ] Space) (T : Set Space) (L : AffineSubspace ℝ Space)
      (hL : L ∈ linesIn T) : L.map (f : Space →ᵃ[ℝ] Space) ∈ linesIn (f '' T) := by
    refine ⟨?_, ?_⟩
    · rw [AffineSubspace.map_direction]
      exact (LinearEquiv.finrank_map_eq f.linear L.direction).trans hL.1
    · rw [AffineSubspace.coe_map]; exact Set.image_mono hL.2
  have back (L : AffineSubspace ℝ Space) :
      (L.map (e.symm : Space →ᵃ[ℝ] Space)).map (e : Space →ᵃ[ℝ] Space) = L := by
    apply SetLike.coe_injective
    simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap]
    exact e.toEquiv.image_symm_image _
  have im : e.symm '' (e '' S) = S := e.toEquiv.symm_image_image S
  constructor
  · intro P
    have inj : Function.Injective
        fun L : AffineSubspace ℝ Space => L.map (e : Space →ᵃ[ℝ] Space) := by
      intro L L' h
      apply SetLike.coe_injective
      apply e.injective.image_injective
      exact congrArg SetLike.coe h
    rw [← Set.ncard_image_of_injective (linesThrough S P) inj]
    congr 1
    ext L
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨L.map (e.symm : Space →ᵃ[ℝ] Space), ⟨?_, ?_⟩, back L⟩
      · have := fwd e.symm _ L h1
        rwa [im] at this
      · exact ⟨e P, h2, e.symm_apply_apply P⟩
    · rintro ⟨L, ⟨h1, h2⟩, rfl⟩
      exact ⟨fwd e S L h1, ⟨P, h2, rfl⟩⟩
  · intro h
    rw [Set.eq_empty_iff_forall_notMem] at h ⊢
    intro L hL
    have := fwd e.symm _ L hL
    rw [im] at this
    exact h _ this

/-- `geo.conics.ruled.proof`. (a) Exactly two lines through every point of the hyperboloid of
one sheet and of the hyperbolic paraboloid; (b) no line in the other three surfaces; both for
all images under affine bijections; and the two lines of the example. -/
theorem ruled :
    ((∀ P ∈ oneSheet, (linesThrough oneSheet P).ncard = 2) ∧
      ∀ P ∈ paraboloid 1, (linesThrough (paraboloid 1) P).ncard = 2) ∧
    (linesIn sphere = ∅ ∧ linesIn twoSheets = ∅ ∧ linesIn (paraboloid (-1)) = ∅) ∧
    (∀ e : Space ≃ᵃ[ℝ] Space,
      (∀ P ∈ e '' oneSheet, (linesThrough (e '' oneSheet) P).ncard = 2) ∧
      (∀ P ∈ e '' paraboloid 1, (linesThrough (e '' paraboloid 1) P).ncard = 2) ∧
      linesIn (e '' sphere) = ∅ ∧ linesIn (e '' twoSheets) = ∅ ∧
      linesIn (e '' paraboloid (-1)) = ∅) ∧
    ∀ t : ℝ, ![1, t, t] ∈ oneSheet ∧ ![1, t, -t] ∈ oneSheet := by
  refine ⟨⟨fun P => step_two, fun P => step_four_hyperbolic⟩,
    ⟨step_three_sphere, step_three_hyperboloid, step_four_elliptic⟩, fun e => ⟨?_, ?_,
      (transport e _).2 step_three_sphere, (transport e _).2 step_three_hyperboloid,
      (transport e _).2 step_four_elliptic⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [(transport e _).1]; exact step_two hP
  · rintro _ ⟨P, hP, rfl⟩
    rw [(transport e _).1]; exact step_four_hyperbolic hP
  · change (1 : ℝ) ^ 2 + t ^ 2 - t ^ 2 = 1; ring
  · change (1 : ℝ) ^ 2 + t ^ 2 - (-t) ^ 2 = 1; ring

end Arche.Lessons.Conics.Ruled
