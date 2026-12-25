import Mathlib.Analysis.Convex.PathConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import Arche.Developments.Treatises.Loops2

/-!
Certificates for the treatise "Loops and coverings", fourth part: the word of a cord. In
`Loops2.lean` a word was turned into a cord. Here a cord is given, and its word is read from the lines
that it crosses.
-/

namespace Arche.Developments.Treatises.Loops4

open Complex Topology Set Loops Loops2

/-- The wall with its two nails, at `0` and at `1`. -/
abbrev Both := Wall {0, 1}

/-- The points of a wall over which a line is drawn upwards from the nail at `0` if `p` is true and
downwards if not, and in the same way from the nail at `1` for `q`; the lines and the nails are taken
out. -/
def Off (p q : Bool) : Set ℂ :=
  {z | ¬ (z.re = 0 ∧ if p then 0 ≤ z.im else z.im ≤ 0) ∧
    ¬ (z.re = 1 ∧ if q then 0 ≤ z.im else z.im ≤ 0)}

theorem off_wall {p q : Bool} {z : ℂ} (h : z ∈ Off p q) : z ∉ ({0, 1} : Set ℂ) := by
  rintro (rfl | rfl)
  · exact h.1 (by simp)
  · exact h.2 (by simp)

/-- `Reads γ w`: following the path `γ` on the wall, one writes the word `w`.

* Nothing is written on a piece of the path that meets neither of the two lines upwards.
* The letter of a nail is written for a piece that begins on the left of this nail and ends on the
  right of it, does not meet the line upwards from the other nail, and passes this nail above, that is,
  never through the points straight below it. Backwards, the barred letter is written.
* The words of two pieces, one after the other, are written one after the other. -/
inductive Reads : {x y : Both} → Path x y → Word (Fin 2) → Prop
  | off {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off true true) : Reads γ []
  | left {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off false true)
      (hx : (x : ℂ).re < 0) (hy : 0 < (y : ℂ).re) : Reads γ [(0, true)]
  | left_back {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off false true)
      (hx : 0 < (x : ℂ).re) (hy : (y : ℂ).re < 0) : Reads γ [(0, false)]
  | right {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off true false)
      (hx : (x : ℂ).re < 1) (hy : 1 < (y : ℂ).re) : Reads γ [(1, true)]
  | right_back {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off true false)
      (hx : 1 < (x : ℂ).re) (hy : (y : ℂ).re < 1) : Reads γ [(1, false)]
  | next {x y z : Both} {γ : Path x y} {δ : Path y z} {v w : Word (Fin 2)} (hγ : Reads γ v)
      (hδ : Reads δ w) : Reads (γ.trans δ) (v ++ w)

/-! ### The cut walls have no holes -/

/-- The part of a cut wall on the left of `1`. -/
def lefts (p : Bool) : Set ℂ := {z | z.re < 1 ∧ ¬ (z.re = 0 ∧ if p then 0 ≤ z.im else z.im ≤ 0)}

/-- The part of a cut wall on the right of `0`. -/
def rights (q : Bool) : Set ℂ := {z | 0 < z.re ∧ ¬ (z.re = 1 ∧ if q then 0 ≤ z.im else z.im ≤ 0)}

/-- The point one step below the nail at `c`, or above it. -/
noncomputable def eye (c : ℝ) (p : Bool) : ℂ := ⟨c, if p then -1 else 1⟩

theorem star_lefts (p : Bool) : StarConvex ℝ (eye 0 p) (lefts p) := by
  intro z hz a b ha hb hab
  obtain ⟨h1, h2⟩ := hz
  have hb' : a = 1 - b := by linarith
  subst hb'
  refine ⟨?_, ?_⟩
  · simp only [eye, add_re, real_smul, mul_re, ofReal_re, ofReal_im]
    rcases le_total z.re 0 with h | h <;> nlinarith
  · rintro ⟨e, f⟩
    simp only [eye, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im] at e f
    have : b * z.re = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | h
    · cases p <;> simp at f <;> linarith
    · refine h2 ⟨h, ?_⟩
      by_contra g
      cases p <;> simp at f g
      · have k := mul_nonneg hb g.le
        have : b = 1 := by linarith
        subst this
        linarith
      · have k := mul_nonneg hb (neg_nonneg.mpr g.le)
        rw [mul_neg] at k
        have : b = 1 := by linarith
        subst this
        linarith

theorem star_rights (q : Bool) : StarConvex ℝ (eye 1 q) (rights q) := by
  intro z hz a b ha hb hab
  obtain ⟨h1, h2⟩ := hz
  have hb' : a = 1 - b := by linarith
  subst hb'
  refine ⟨?_, ?_⟩
  · simp only [eye, add_re, real_smul, mul_re, ofReal_re, ofReal_im]
    rcases hb.eq_or_lt with rfl | hb
    · norm_num
    · nlinarith [mul_pos hb h1]
  · rintro ⟨e, f⟩
    simp only [eye, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im] at e f
    have : b * (z.re - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | h
    · cases q <;> simp at f <;> linarith
    · refine h2 ⟨by linarith, ?_⟩
      by_contra g
      cases q <;> simp at f g
      · have k := mul_nonneg hb g.le
        have : b = 1 := by linarith
        subst this
        linarith
      · have k := mul_nonneg hb (neg_nonneg.mpr g.le)
        rw [mul_neg] at k
        have : b = 1 := by linarith
        subst this
        linarith

theorem eye_lefts (p : Bool) : eye 0 p ∈ lefts p := by
  cases p <;> simp [eye, lefts]

theorem eye_rights (q : Bool) : eye 1 q ∈ rights q := by
  cases q <;> simp [eye, rights]

theorem open_half (c : ℝ) (p : Bool) :
    IsOpen {z : ℂ | ¬ (z.re = c ∧ if p then 0 ≤ z.im else z.im ≤ 0)} := by
  rw [← isClosed_compl_iff]
  have : {z : ℂ | ¬ (z.re = c ∧ if p then 0 ≤ z.im else z.im ≤ 0)}ᶜ =
      {z | z.re = c} ∩ {z | if p then 0 ≤ z.im else z.im ≤ 0} := by
    ext z; simp
  rw [this]
  refine (isClosed_eq continuous_re continuous_const).inter ?_
  cases p
  · exact isClosed_le continuous_im continuous_const
  · exact isClosed_le continuous_const continuous_im

/-- "Cut the wall along both lines, and what is left has no hole." It is in one piece, and in it every
two paths with the same ends can be pulled into each other. This holds for lines upwards and also for
lines downwards. -/
theorem cut_wall (p q : Bool) : IsSimplyConnected (Off p q) := by
  let A : Set (Off p q) := Subtype.val ⁻¹' {z : ℂ | z.re < 1}
  let B : Set (Off p q) := Subtype.val ⁻¹' {z : ℂ | 0 < z.re}
  have oA : IsOpen A := (isOpen_lt continuous_re continuous_const).preimage continuous_subtypeVal
  have oB : IsOpen B := (isOpen_lt continuous_const continuous_re).preimage continuous_subtypeVal
  let eA : A ≃ₜ lefts p :=
    { toFun := fun z => ⟨z.1.1, z.2, z.1.2.1⟩
      invFun := fun z => ⟨⟨z.1, z.2.2, fun h => (z.2.1.ne h.1).elim⟩, z.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eB : B ≃ₜ rights q :=
    { toFun := fun z => ⟨z.1.1, z.2, z.1.2.2⟩
      invFun := fun z => ⟨⟨z.1, fun h => (z.2.1.ne' h.1).elim, z.2.2⟩, z.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (star_lefts p).contractibleSpace ⟨_, eye_lefts p⟩
  have := (star_rights q).contractibleSpace ⟨_, eye_rights q⟩
  have : SimplyConnectedSpace A := eA.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace B := eB.toHomotopyEquiv.simplyConnectedSpace
  have strip : IsPathConnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPathConnected
      ⟨1 / 2, by norm_num⟩
  have inter : IsPathConnected (A ∩ B) := by
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    convert strip using 1
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, fun h => h1.ne' h.1, fun h => h2.ne h.1⟩, ⟨h2, h1⟩, rfl⟩
  refine TauCeti.simplyConnectedSpace_of_interior_union (A := A) (B := B) ?_ inter
  rw [oA.interior_eq, oB.interior_eq, eq_univ_iff_forall]
  intro z
  rcases lt_or_ge z.1.re 1 with h | h
  · exact .inl h
  · exact .inr (show 0 < z.1.re by linarith)

/-! ### Paths in a part of the wall -/

theorem unique {S : Set ℂ} (hS : IsSimplyConnected S) (sub : ∀ z ∈ S, z ∉ ({0, 1} : Set ℂ))
    {x y : Both} (γ δ : Path x y) (hγ : ∀ t, (γ t : ℂ) ∈ S) (hδ : ∀ t, (δ t : ℂ) ∈ S) :
    γ.Homotopic δ := by
  have := hS.simplyConnectedSpace
  have hx : (x : ℂ) ∈ S := by simpa using hγ 0
  have hy : (y : ℂ) ∈ S := by simpa using hγ 1
  let into : C(S, Both) := ⟨fun z => ⟨z.1, sub _ z.2⟩, by fun_prop⟩
  let lift (ε : Path x y) (h : ∀ t, (ε t : ℂ) ∈ S) : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨ε t, h t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift δ hδ)).map into

theorem exists_in {S : Set ℂ} (hS : IsPathConnected S) (sub : ∀ z ∈ S, z ∉ ({0, 1} : Set ℂ))
    {x y : Both} (hx : (x : ℂ) ∈ S) (hy : (y : ℂ) ∈ S) :
    ∃ γ : Path x y, ∀ t, (γ t : ℂ) ∈ S := by
  have j := hS.joinedIn _ hx _ hy
  exact ⟨⟨⟨fun t => ⟨j.somePath t, sub _ (j.somePath_mem t)⟩, by fun_prop⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩, j.somePath_mem⟩

/-- Paths up to pulling about. -/
abbrev Way (x y : Both) := Path.Homotopic.Quotient x y

theorem ring_off : ((ring : Both) : ℂ) ∈ Off true true := by norm_num [ring, Off]

/-- A way from the ring to each point of the cut wall, inside the cut wall. -/
theorem ways : ∃ c : ∀ x : Both, (x : ℂ) ∈ Off true true → Way ring x,
    (∀ (x y : Both) (hx : (x : ℂ) ∈ Off true true) (hy : (y : ℂ) ∈ Off true true) (γ : Path x y),
      (∀ t, (γ t : ℂ) ∈ Off true true) → (c x hx).trans (.mk γ) = c y hy) ∧
    c ring ring_off = .refl ring := by
  have cw := cut_wall true true
  choose c hc using fun (x : Both) (hx : (x : ℂ) ∈ Off true true) =>
    exists_in cw.isPathConnected (fun _ => off_wall) ring_off hx
  refine ⟨fun x hx => .mk (c x hx), fun x y hx hy γ h => ?_, ?_⟩
  · refine Path.Homotopic.Quotient.eq.mpr
      (unique cw (fun _ => off_wall) _ _ (fun t => ?_) (hc y hy))
    rw [Path.trans_apply]
    split_ifs
    · exact hc x hx _
    · exact h _
  · exact Path.Homotopic.Quotient.eq.mpr
      (unique cw (fun _ => off_wall) _ _ (hc _ _) fun _ => ring_off)

/-- The ways chosen in `ways`. -/
noncomputable def ways' := ways.choose

theorem ways_eq {x y : Both} (hx : (x : ℂ) ∈ Off true true) (hy : (y : ℂ) ∈ Off true true)
    (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off true true) :
    (ways' x hx).trans (.mk γ) = ways' y hy := ways.choose_spec.1 x y hx hy γ h
theorem ways_ring : ways' ring ring_off = .refl ring := ways.choose_spec.2

theorem trans_mem {S : Set ℂ} {x y z : Both} {γ : Path x y} {δ : Path y z}
    (h : ∀ t, (γ t : ℂ) ∈ S) (k : ∀ t, (δ t : ℂ) ∈ S) (t) : ((γ.trans δ) t : ℂ) ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact k _

/-- A path over a line is the standard one, with ways in the cut wall before and after. -/
theorem over_line {V L R : Set ℂ} {n : Path ring ring} (hV : IsSimplyConnected V)
    (offV : ∀ z ∈ V, z ∉ ({0, 1} : Set ℂ)) (hL : IsPathConnected L) (hR : IsPathConnected R)
    (LV : L ⊆ V) (RV : R ⊆ V) (LU : L ⊆ Off true true) (RU : R ⊆ Off true true)
    {l r : Both} (h₁ : Path ring l) (h₂ : Path l r) (h₃ : Path r ring)
    (hn : (Path.Homotopic.Quotient.mk n) = ((Path.Homotopic.Quotient.mk h₁).trans (.mk h₂)).trans (.mk h₃))
    (m₁ : ∀ t, (h₁ t : ℂ) ∈ Off true true) (m₂ : ∀ t, (h₂ t : ℂ) ∈ V)
    (m₃ : ∀ t, (h₃ t : ℂ) ∈ Off true true) (hl : (l : ℂ) ∈ L) (hr : (r : ℂ) ∈ R)
    {x y : Both} (hx : (x : ℂ) ∈ L) (hy : (y : ℂ) ∈ R) (γ : Path x y) (hγ : ∀ t, (γ t : ℂ) ∈ V) :
    (ways' x (LU hx)).trans (.mk γ) = (Path.Homotopic.Quotient.mk n).trans (ways' y (RU hy)) := by
  obtain ⟨j, hj⟩ := exists_in hL (fun z h => offV z (LV h)) hl hx
  obtain ⟨k, hk⟩ := exists_in hR (fun z h => offV z (RV h)) hr hy
  have e : Path.Homotopic.Quotient.mk (j.trans γ) = .mk (h₂.trans k) :=
    Path.Homotopic.Quotient.eq.mpr (unique hV offV _ _
      (trans_mem (fun t => LV (hj t)) hγ) (trans_mem m₂ fun t => RV (hk t)))
  have a := ways_eq (LU hl) (LU hx) j fun t => LU (hj t)
  have b := ways_eq (RU hr) (RU hy) k fun t => RU (hk t)
  have c := ways_eq ring_off (LU hl) h₁ m₁
  have d := ways_eq (RU hr) ring_off h₃ m₃
  rw [ways_ring, Path.Homotopic.Quotient.refl_trans] at c
  rw [ways_ring] at d
  have d' : (Path.Homotopic.Quotient.mk h₃).trans (ways' r (RU hr)) = .refl r := by
    have : ways' r (RU hr) = (Path.Homotopic.Quotient.mk h₃).symm := by
      calc _ = ((ways' r (RU hr)).trans (.mk h₃)).trans (Path.Homotopic.Quotient.mk h₃).symm := by
              rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
                Path.Homotopic.Quotient.trans_refl]
        _ = _ := by rw [d, Path.Homotopic.Quotient.refl_trans]
    rw [this, Path.Homotopic.Quotient.trans_symm]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at e
  rw [← a, ← b, ← c, hn, Path.Homotopic.Quotient.trans_assoc, e]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk h₃), d', Path.Homotopic.Quotient.refl_trans]

/-- The point of the circle round a nail, at the angle `s` half turns below the ring. -/
theorem circle_re_im (c e s : ℝ) :
    ((c : ℂ) + e * (1 / 2 * exp (-(Real.pi * I * s)))).re = c + e * (1 / 2 * Real.cos (Real.pi * s)) ∧
    ((c : ℂ) + e * (1 / 2 * exp (-(Real.pi * I * s)))).im = - (e * (1 / 2 * Real.sin (Real.pi * s))) := by
  have : exp (-(Real.pi * I * s)) = ⟨Real.cos (Real.pi * s), - Real.sin (Real.pi * s)⟩ := by
    apply Complex.ext <;> simp [exp_re, exp_im]
  rw [this]
  constructor <;> simp

/-- An arc of the circle of radius `1/2` round the nail at `c`, from `s` to `s + 1` half turns. -/
noncomputable def arc (c e s : ℝ) (t : unitInterval) : ℂ :=
  (c : ℂ) + e * (1 / 2 * exp (-(Real.pi * I * ((s + t : ℝ) : ℂ))))

theorem arc_cont (c e s : ℝ) : Continuous (arc c e s) := by unfold arc; fun_prop

theorem arc_low (t : unitInterval) : 0 ≤ Real.sin (Real.pi * (0 + t)) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
    (by have := t.2.2; nlinarith [Real.pi_pos])

theorem arc_high (t : unitInterval) : Real.sin (Real.pi * (1 + t)) ≤ 0 := by
  have := arc_low t
  rw [mul_add, mul_one, add_comm, Real.sin_add_pi]
  rw [zero_add] at this
  linarith

theorem arc_left_low (t) : arc 0 1 0 t ∈ Off true true := by
  obtain ⟨h1, h2⟩ := circle_re_im 0 1 (0 + t)
  have s := arc_low t
  have q := Real.sin_sq_add_cos_sq (Real.pi * (0 + t))
  have b := Real.cos_le_one (Real.pi * (0 + t))
  constructor <;> rintro ⟨h, k⟩ <;> simp only [ite_true, arc, h1, h2] at h k <;> nlinarith

theorem arc_left_high (t) : arc 0 1 1 t ∈ Off false true := by
  obtain ⟨h1, h2⟩ := circle_re_im 0 1 (1 + t)
  have s := arc_high t
  have q := Real.sin_sq_add_cos_sq (Real.pi * (1 + t))
  have b := Real.cos_le_one (Real.pi * (1 + t))
  constructor <;> rintro ⟨h, k⟩ <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, arc, h1, h2] at h k <;> nlinarith

theorem arc_right_high (t) : arc 1 (-1) 0 t ∈ Off true false := by
  obtain ⟨h1, h2⟩ := circle_re_im 1 (-1) (0 + t)
  have s := arc_low t
  have q := Real.sin_sq_add_cos_sq (Real.pi * (0 + t))
  have b := Real.cos_le_one (Real.pi * (0 + t))
  constructor <;> rintro ⟨h, k⟩ <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, arc, h1, h2] at h k <;> nlinarith

theorem arc_right_low (t) : arc 1 (-1) 1 t ∈ Off true true := by
  obtain ⟨h1, h2⟩ := circle_re_im 1 (-1) (1 + t)
  have s := arc_high t
  have q := Real.sin_sq_add_cos_sq (Real.pi * (1 + t))
  have b := Real.cos_le_one (Real.pi * (1 + t))
  constructor <;> rintro ⟨h, k⟩ <;> simp only [ite_true, arc, h1, h2] at h k <;> nlinarith

/-- An arc as a path on the wall. -/
noncomputable def arcPath {c e s : ℝ} {S : Set ℂ} (h : ∀ t, arc c e s t ∈ S)
    (sub : ∀ z ∈ S, z ∉ ({0, 1} : Set ℂ)) (x y : Both) (hx : arc c e s 0 = x) (hy : arc c e s 1 = y) :
    Path x y :=
  ⟨⟨fun t => ⟨arc c e s t, sub _ (h t)⟩, by have := arc_cont c e s; fun_prop⟩, Subtype.ext hx,
    Subtype.ext hy⟩

theorem exp_one : exp (-(Real.pi * I)) = -1 := by rw [exp_neg, exp_pi_mul_I]; norm_num
theorem exp_two : exp (-(Real.pi * I * 2)) = 1 := by
  rw [show -(Real.pi * I * 2 : ℂ) = -(2 * Real.pi * I) by ring, exp_neg, exp_two_pi_mul_I, inv_one]

/-- The point opposite to the ring on the circle round the left nail. -/
noncomputable def farLeft : Both := ⟨-1 / 2, by norm_num⟩

/-- The point opposite to the ring on the circle round the right nail. -/
noncomputable def farRight : Both := ⟨3 / 2, by norm_num⟩

/-- From the ring below the left nail, and back over it; over the right nail, and back below it. -/
noncomputable def ll : Path ring farLeft := arcPath arc_left_low (fun _ => off_wall) _ _
  (by simp [arc, ring]) (by simp [arc, farLeft]; norm_num)
noncomputable def lh : Path farLeft ring := arcPath arc_left_high (fun _ => off_wall) _ _
  (by simp [arc, farLeft]; norm_num)
  (by norm_num [arc, ring, exp_two])
noncomputable def rh : Path ring farRight := arcPath arc_right_high (fun _ => off_wall) _ _
  (by norm_num [arc, ring]) (by simp [arc, farRight]; norm_num)
noncomputable def rl : Path farRight ring := arcPath arc_right_low (fun _ => off_wall) _ _
  (by simp [arc, farRight]; norm_num)
  (by norm_num [arc, ring, exp_two])

theorem round_left : roundLeft = ll.trans lh := by
  ext1; funext t
  rw [Path.trans_apply]
  split_ifs with h
  · refine Subtype.ext ?_
    change 1 / 2 * exp _ = (0 : ℝ) + (1 : ℝ) * (1 / 2 * exp _)
    push_cast
    ring_nf
  · refine Subtype.ext ?_
    change 1 / 2 * exp _ = (0 : ℝ) + (1 : ℝ) * (1 / 2 * exp _)
    push_cast
    ring_nf

theorem round_right : roundRight = rh.trans rl := by
  ext1; funext t
  rw [Path.trans_apply]
  split_ifs with h
  · refine Subtype.ext ?_
    change 1 - 1 / 2 * exp _ = (1 : ℝ) + (-1 : ℝ) * (1 / 2 * exp _)
    push_cast
    ring_nf
  · refine Subtype.ext ?_
    change 1 - 1 / 2 * exp _ = (1 : ℝ) + (-1 : ℝ) * (1 / 2 * exp _)
    push_cast
    ring_nf

theorem lefts_conn : IsPathConnected (lefts true) :=
  (star_lefts true).isPathConnected (eye_lefts true)
theorem rights_conn : IsPathConnected (rights true) :=
  (star_rights true).isPathConnected (eye_rights true)
theorem outer_left : IsPathConnected {z : ℂ | z.re < 0} :=
  (convex_halfSpace_re_lt 0).isPathConnected ⟨-1, by simp⟩
theorem outer_right : IsPathConnected {z : ℂ | 1 < z.re} :=
  (convex_halfSpace_re_gt 1).isPathConnected ⟨2, by simp⟩

theorem out_left (p q) {z : ℂ} (h : z.re < 0) : z ∈ Off p q :=
  ⟨fun k => h.ne k.1, fun k => by linarith [k.1]⟩
theorem out_right (p q) {z : ℂ} (h : 1 < z.re) : z ∈ Off p q :=
  ⟨fun k => by linarith [k.1], fun k => h.ne' k.1⟩
theorem in_left (q) {z : ℂ} (h : z ∈ lefts true) : z ∈ Off true q := ⟨h.2, fun k => h.1.ne k.1⟩
theorem in_right (p) {z : ℂ} (h : z ∈ rights true) : z ∈ Off p true := ⟨fun k => h.1.ne' k.1, h.2⟩

theorem over_left {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off false true)
    (hx : (x : ℂ).re < 0) (hy : 0 < (y : ℂ).re) :
    ∃ ox oy, (ways' x ox).trans (.mk γ) = (Path.Homotopic.Quotient.mk roundLeft).trans (ways' y oy) :=
  have y1 : (y : ℂ) ∈ Off false true := by simpa using h 1
  ⟨_, _, over_line (cut_wall false true) (fun _ => off_wall) outer_left rights_conn
    (fun _ => out_left _ _) (fun _ => in_right _) (fun _ => out_left _ _) (fun _ => in_right _)
    ll lh (.refl ring)
    (by rw [round_left, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl])
    arc_left_low arc_left_high (fun _ => ring_off) (by norm_num [farLeft])
    (by norm_num [ring, rights]) hx ⟨hy, y1.2⟩ γ h⟩

theorem over_right {x y : Both} (γ : Path x y) (h : ∀ t, (γ t : ℂ) ∈ Off true false)
    (hx : (x : ℂ).re < 1) (hy : 1 < (y : ℂ).re) :
    ∃ ox oy, (ways' x ox).trans (.mk γ) = (Path.Homotopic.Quotient.mk roundRight).trans (ways' y oy) :=
  have x0 : (x : ℂ) ∈ Off true false := by simpa using h 0
  ⟨_, _, over_line (cut_wall true false) (fun _ => off_wall) lefts_conn outer_right
    (fun _ => in_left _) (fun _ => out_right _ _) (fun _ => in_left _) (fun _ => out_right _ _)
    (.refl ring) rh rl
    (by rw [round_right, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans])
    (fun _ => ring_off) arc_right_high arc_right_low (by norm_num [ring, lefts])
    (by norm_num [farRight]) ⟨hx, x0.1⟩ hy γ h⟩

theorem back {x y : Both} {γ : Path x y} {ox oy} {n : Path ring ring}
    (h : (ways' y oy).trans (.mk γ.symm) = (Path.Homotopic.Quotient.mk n).trans (ways' x ox)) :
    (ways' x ox).trans (.mk γ) = (Path.Homotopic.Quotient.mk n.symm).trans (ways' y oy) := by
  rw [Path.Homotopic.Quotient.mk_symm] at h ⊢
  have h' := congrArg (fun w => ((Path.Homotopic.Quotient.mk n).symm.trans w).trans (.mk γ)) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h'
  rw [h', ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem cord_append (v w : Word (Fin 2)) :
    Path.Homotopic.Quotient.mk (cord (v ++ w)) = (Path.Homotopic.Quotient.mk (cord v)).trans (.mk (cord w)) := by
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq, ← name_eq, name_trans,
    name_cord, name_cord, name_cord, FreeGroup.mul_mk]

theorem cord_single (i : Fin 2) (b : Bool) : Path.Homotopic.Quotient.mk (cord [(i, b)]) =
    .mk (if b then Loops2.round i else (Loops2.round i).symm) := by
  rw [Path.Homotopic.Quotient.eq, ← name_eq, name_cord]
  cases b <;> simp [name_symm, name_round] <;> rfl

/-- The word of a piece of cord says what the piece is, up to ways in the cut wall. -/
theorem reads_way {x y : Both} {γ : Path x y} {w : Word (Fin 2)} (h : Reads γ w) :
    ∃ ox oy, (ways' x ox).trans (.mk γ) = (Path.Homotopic.Quotient.mk (cord w)).trans (ways' y oy) := by
  induction h with
  | off γ h =>
    have h0 := h 0
    have h1 := h 1
    rw [γ.source] at h0
    rw [γ.target] at h1
    refine ⟨h0, h1, ?_⟩
    rw [ways_eq h0 h1 γ h]
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  | left γ h hx hy => rw [cord_single]; exact over_left γ h hx hy
  | right γ h hx hy => rw [cord_single]; exact over_right γ h hx hy
  | left_back γ h hx hy =>
    rw [cord_single]
    obtain ⟨a, b, e⟩ := over_left γ.symm (fun t => h _) hy hx
    exact ⟨b, a, back e⟩
  | right_back γ h hx hy =>
    rw [cord_single]
    obtain ⟨a, b, e⟩ := over_right γ.symm (fun t => h _) hy hx
    exact ⟨b, a, back e⟩
  | next _ _ ih ih' =>
    obtain ⟨a, b, e⟩ := ih
    obtain ⟨b', c, e'⟩ := ih'
    refine ⟨a, c, ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, e,
      Path.Homotopic.Quotient.trans_assoc, e', cord_append, Path.Homotopic.Quotient.trans_assoc]

/-- "Follow the cord [...] and write `a` when it crosses the left line to the right, `ā` when it crosses
it to the left, and `b`, `b̄` for the other nail. [...] The word tells everything. [...] So two cords
that cross the lines in the same order can be pulled into each other."

Take any two paths on the wall with the same ends, which need not be a ring, whose words are read as in
`Reads`. If the words are the same, and even if they only give the same element of the free group, the
paths can be pulled into each other; and only then. -/
theorem word_tells {x y : Both} {γ δ : Path x y} {v w : Word (Fin 2)} (hγ : Reads γ v)
    (hδ : Reads δ w) : γ.Homotopic δ ↔ FreeGroup.mk v = FreeGroup.mk w := by
  obtain ⟨a, b, e⟩ := reads_way hγ
  obtain ⟨_, _, e'⟩ := reads_way hδ
  rw [← cord_homotopic_iff, ← Path.Homotopic.Quotient.eq, ← Path.Homotopic.Quotient.eq]
  constructor
  · intro h
    rw [h, e'] at e
    have := congrArg (fun q => q.trans (ways' y b).symm) e
    simpa [Path.Homotopic.Quotient.trans_assoc] using this.symm
  · intro h
    rw [h, ← e'] at e
    have := congrArg (fun q => (ways' x a).symm.trans q) e
    simpa [← Path.Homotopic.Quotient.trans_assoc] using this

/-- "*The cord comes free exactly when its word cancels.*" Here the cord is any closed path whose word
can be read from the lines it crosses, and it may begin at any point off the lines. -/
theorem comes_free {x : Both} {γ : Path x x} {w : Word (Fin 2)} (h : Reads γ w) :
    γ.Homotopic (.refl x) ↔ Cancels w := by
  have ox : (x : ℂ) ∈ Off true true := (reads_way h).choose
  rw [word_tells h (.off (.refl x) fun _ => ox), cancels_iff_mk]
  rfl

/-- Every word is the word of some cord from the ring to the ring. -/
theorem every_word_read (w : Word (Fin 2)) : ∃ γ : Path ring ring, Reads γ w := by
  have off : ∀ {x y : Both} (γ : Path x y), (∀ t, (γ t : ℂ) ∈ Off true true) → Reads γ [] := .off
  have sing (i : Fin 2) (b : Bool) : ∃ γ : Path ring ring, Reads γ [(i, b)] := by
    fin_cases i <;> cases b
    · exact ⟨_, .next (.left_back lh.symm (fun t => arc_left_high _) (by norm_num [ring])
        (by norm_num [farLeft])) (off ll.symm fun t => arc_left_low _)⟩
    · exact ⟨_, .next (off ll arc_left_low) (.left lh arc_left_high (by norm_num [farLeft])
        (by norm_num [ring]))⟩
    · exact ⟨_, .next (off rl.symm fun t => arc_right_low _) (.right_back rh.symm
        (fun t => arc_right_high _) (by norm_num [farRight]) (by norm_num [ring]))⟩
    · exact ⟨_, .next (.right rh arc_right_high (by norm_num [ring]) (by norm_num [farRight]))
        (off rl arc_right_low)⟩
  induction w with
  | nil => exact ⟨.refl ring, off _ fun _ => ring_off⟩
  | cons l w ih =>
    obtain ⟨γ, h⟩ := sing l.1 l.2
    obtain ⟨δ, k⟩ := ih
    exact ⟨_, h.next k⟩

end Arche.Developments.Treatises.Loops4
