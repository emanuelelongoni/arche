import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.LineBundles
import Arche.Lessons.Sheaves.Nerve
import Arche.Lessons.Sheaves.EgFunctions

/-! Certificate for `top.choices.false-any-cover.witness`: the first cohomology group depends on the
cover, and not only on its pattern. -/

namespace Arche.Lessons.LocalChoices.AnyCover
open TopologicalSpace Sheaves SharedClasses

/-! ### The claim -/

/-- A cover by nonempty connected open sets. -/
def Good {X : Type} [TopologicalSpace X] {m : ℕ} (U : Fin m → Opens X) : Prop :=
  ⨆ i, U i = ⊤ ∧ ∀ i, IsConnected (U i : Set X)

/-- The same pattern: the same sets of indices have a common point. -/
def SamePattern {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    (U : Fin m → Opens X) (V : Fin m → Opens Y) : Prop :=
  ∀ I : Finset (Fin m), I.Nonempty → ((∃ x, ∀ i ∈ I, x ∈ U i) ↔ ∃ y, ∀ i ∈ I, y ∈ V i)

/-- `Ȟ¹(U, ℤ_X)`. -/
abbrev H1 {X : Type} [TopologicalSpace X] {m : ℕ} (U : Fin m → Opens X) := H (constantSheaf X ℤ) U 1

/-- First part of the claim: the group depends only on the space. -/
def SpaceClaim : Prop := ∀ (X : Type) [TopologicalSpace X] (m n : ℕ) (U : Fin m → Opens X)
  (V : Fin n → Opens X), Good U → Good V → Nonempty (H1 U ≃+ H1 V)

/-- Second part of the claim: the group depends only on the pattern. -/
def PatternClaim : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ)
  (U : Fin m → Opens X) (V : Fin m → Opens Y), Good U → Good V → SamePattern U V →
    Nonempty (H1 U ≃+ H1 V)

/-- The second part of the claim for the covers of one and the same space. -/
def PatternClaimFor (X : Type) [TopologicalSpace X] : Prop := ∀ (m : ℕ)
  (U V : Fin m → Opens X), Good U → Good V → SamePattern U V → Nonempty (H1 U ≃+ H1 V)

/-! ### Step 1: one set -/

section
variable {X : Type} [TopologicalSpace X] {F : Presheaf X}

/-- A cochain of degree `1` for one set has only the entry `f_{11} = 0`. -/
lemma one_cochain (U : Fin 1 → Opens X) (f : C F U 1) : f = 0 :=
  Subtype.ext (funext fun i => f.2.2 i 0 1 (by decide) (Subsingleton.elim _ _))

/-- Step 1: for one set the group is `0`. -/
lemma one_set (U : Fin 1 → Opens X) (c : H F U 1) : c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H f => rw [show f = 0 from Subtype.ext (one_cochain U f.1)]; rfl

/-! ### Two sets -/

/-- There are no three different indices, so every cochain of degree `1` is a cocycle. -/
lemma all_cocycles (U : Fin 2 → Opens X) (f : C F U 1) : δ F U 1 f = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  have h : ¬ Function.Injective i := fun h => by simpa using Fintype.card_le_of_injective i h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, e, hab⟩ := h
  exact (δ F U 1 f).2.2 i a b hab e

/-- The entries of the cocycle with a given `f_{12}`. -/
def entries {U : Fin 2 → Opens X} (s : F.sec (U 0 ⊓ U 1)) : ∀ i j : Fin 2, F.sec (U i ⊓ U j)
  | 0, 0 => 0
  | 0, 1 => s
  | 1, 0 => -F.res (le_inf inf_le_right inf_le_left) s
  | 1, 1 => 0

/-- A cocycle is given by `f_{12}`, which is arbitrary. -/
def pair {U : Fin 2 → Opens X} (s : F.sec (U 0 ⊓ U 1)) : Z1 F U := ⟨entries s, fun i j k => by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [entries]⟩

lemma pair_entry {U : Fin 2 → Opens X} (s : F.sec (U 0 ⊓ U 1)) : (pair s).1 0 1 = s := rfl

/-- `f` is a coboundary as soon as `f_{12} = g_2 - g_1`. -/
lemma coboundary {U : Fin 2 → Opens X} (f : Z1 F U) : cls F U f = 0 ↔
    ∃ (g₀ : F.sec (U 0)) (g₁ : F.sec (U 1)),
      f.1 0 1 = F.res inf_le_right g₁ - F.res inf_le_left g₀ := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g 0, g 1, hg 0 1⟩
  · rintro ⟨g₀, g₁, h⟩
    let g : ∀ i : Fin 2, F.sec (U i) := fun i => match i with | 0 => g₀ | 1 => g₁
    refine ⟨g, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (Z1.self f.2 0).trans (sub_self _).symm
    · exact h
    · have := Z1.symm f.2 (i := 0) (j := 1) (V := U 1 ⊓ U 0) (le_inf inf_le_right inf_le_left) le_rfl
      rw [F.res_self, h] at this
      refine this.trans ?_
      simp [g]
    · exact (Z1.self f.2 1).trans (sub_self _).symm

/-- Sections of a constant sheaf over a connected set are constant. -/
lemma constant {W : Opens X} (hW : IsConnected (W : Set X)) (s : (constantSheaf X ℤ).sec W)
    (x y : W) : s.1 x = s.1 y := by
  obtain ⟨a, rfl⟩ := (EgFunctions.const_bijective (A := ℤ) hW).2 s
  rfl

/-- Step 2: two connected sets whose intersection consists of two disjoint connected open sets `P`
and `Q`. If `f_{12}` is `a` on `P` and `b` on `Q`, then `(a, b) ↦ a - b` is an isomorphism from the
group to `ℤ`. -/
theorem two_parts {U : Fin 2 → Opens X} (hU : ∀ i, IsConnected (U i : Set X)) {P Q : Opens X}
    (hP : IsConnected (P : Set X)) (hQ : IsConnected (Q : Set X)) (dis : Disjoint (P : Set X) Q)
    (hPQ : U 0 ⊓ U 1 = P ⊔ Q) : ∃ e : H1 U ≃+ ℤ, ∀ (f : Z1 (constantSheaf X ℤ) U) (x y : X)
      (_ : x ∈ P) (_ : y ∈ Q) (hx : x ∈ U 0 ⊓ U 1) (hy : y ∈ U 0 ⊓ U 1),
      e (cls _ U f) = (f.1 0 1).1 ⟨x, hx⟩ - (f.1 0 1).1 ⟨y, hy⟩ := by
  classical
  obtain ⟨p, hp⟩ := hP.nonempty
  obtain ⟨q, hq⟩ := hQ.nonempty
  have lP : P ≤ U 0 ⊓ U 1 := hPQ ▸ le_sup_left
  have lQ : Q ≤ U 0 ⊓ U 1 := hPQ ▸ le_sup_right
  -- `f_{12}` is a pair of integers
  have cP (s : (constantSheaf X ℤ).sec (U 0 ⊓ U 1)) (x) (hx : x ∈ P) :
      s.1 ⟨x, lP hx⟩ = s.1 ⟨p, lP hp⟩ :=
    constant hP ((constantSheaf X ℤ).res lP s) ⟨x, hx⟩ ⟨p, hp⟩
  have cQ (s : (constantSheaf X ℤ).sec (U 0 ⊓ U 1)) (x) (hx : x ∈ Q) :
      s.1 ⟨x, lQ hx⟩ = s.1 ⟨q, lQ hq⟩ :=
    constant hQ ((constantSheaf X ℤ).res lQ s) ⟨x, hx⟩ ⟨q, hq⟩
  let φ : Z1 (constantSheaf X ℤ) U →+ ℤ :=
    AddMonoidHom.mk' (fun f => (f.1 0 1).1 ⟨p, lP hp⟩ - (f.1 0 1).1 ⟨q, lQ hq⟩) fun f g => by
      change ((f.1 0 1).1 _ + (g.1 0 1).1 _) - ((f.1 0 1).1 _ + (g.1 0 1).1 _) = _
      ring
  have surj : Function.Surjective φ := by
    intro a
    let s : (U 0 ⊓ U 1 : Opens X) → ℤ := fun x => if x.1 ∈ P then a else 0
    have hs : IsLocallyConstant s := by
      refine (constantCondition X ℤ).loc (U := U 0 ⊓ U 1) (f := s) fun x hx => ?_
      rcases (show x ∈ P ⊔ Q from hPQ ▸ hx) with h | h
      · refine ⟨P, h, lP, ?_⟩
        have : (fun y : P => s ⟨y.1, lP y.2⟩) = fun _ => a := funext fun y => ite_eq_left y.2
        exact this ▸ IsLocallyConstant.const a
      · refine ⟨Q, h, lQ, ?_⟩
        have : (fun y : Q => s ⟨y.1, lQ y.2⟩) = fun _ => 0 :=
          funext fun y => ite_eq_right fun h' => Set.disjoint_left.1 dis h' y.2
        exact this ▸ IsLocallyConstant.const 0
    refine ⟨pair (F := constantSheaf X ℤ) ⟨s, hs⟩, ?_⟩
    change s ⟨p, lP hp⟩ - s ⟨q, lQ hq⟩ = a
    simp only [s]
    rw [ite_eq_left (show p ∈ P from hp),
      ite_eq_right fun h' : q ∈ P => Set.disjoint_left.1 dis h' hq, sub_zero]
  have ker (f) : cls _ U f = 0 ↔ φ f = 0 := by
    rw [coboundary]
    constructor
    · -- the arcs are connected, so the coboundaries are the pairs `(g₂ - g₁, g₂ - g₁)`
      rintro ⟨g₀, g₁, h⟩
      have v (x) (hx : x ∈ U 0 ⊓ U 1) : (f.1 0 1).1 ⟨x, hx⟩ = g₁.1 ⟨x, hx.2⟩ - g₀.1 ⟨x, hx.1⟩ :=
        congrFun (congrArg Subtype.val h) ⟨x, hx⟩
      change (f.1 0 1).1 _ - (f.1 0 1).1 _ = 0
      rw [v, v, constant (hU 0) g₀ ⟨p, (lP hp).1⟩ ⟨q, (lQ hq).1⟩,
        constant (hU 1) g₁ ⟨p, (lP hp).2⟩ ⟨q, (lQ hq).2⟩, sub_self]
    · intro h
      refine ⟨0, EgFunctions.const _ ((f.1 0 1).1 ⟨p, lP hp⟩), Subtype.ext (funext fun x => ?_)⟩
      change (f.1 0 1).1 x = (f.1 0 1).1 ⟨p, lP hp⟩ - 0
      rw [sub_zero]
      rcases (show x.1 ∈ P ⊔ Q from hPQ ▸ x.2) with hx | hx
      · exact cP _ x.1 hx
      · exact (cQ _ x.1 hx).trans (sub_eq_zero.1 h).symm
  refine ⟨equivOf φ surj ker, fun f x y hx hy _ _ => (equivOf_cls φ surj ker f).trans ?_⟩
  exact congrArg₂ (· - ·) (cP _ x hx).symm (cQ _ y hy).symm

/-- Step 3: if the intersection is connected, `f_{12}` is one integer `a`, the coboundary of
`g_1 = 0`, `g_2 = a`. -/
theorem one_part {U : Fin 2 → Opens X} (h : IsConnected ((U 0 ⊓ U 1 : Opens X) : Set X))
    (c : H1 U) : c = 0 := by
  obtain ⟨f, rfl⟩ := cls_surjective _ U c
  obtain ⟨a, ha⟩ := (EgFunctions.const_bijective (A := ℤ) h).2 (f.1 0 1)
  refine (coboundary f).2 ⟨0, EgFunctions.const _ a, ?_⟩
  rw [← ha, map_zero, sub_zero]
  rfl

end

/-- Two covers by two sets that meet have the same pattern. -/
lemma pattern_two {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Fin 2 → Opens X}
    {V : Fin 2 → Opens Y} (hU : ∃ x, x ∈ U 0 ⊓ U 1) (hV : ∃ y, y ∈ V 0 ⊓ V 1) : SamePattern U V := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  exact fun I _ => iff_of_true ⟨x, fun i _ => by fin_cases i; exacts [hx.1, hx.2]⟩
    ⟨y, fun i _ => by fin_cases i; exacts [hy.1, hy.2]⟩

/-! ### The two arcs: the circle without `1` and the circle without `-1` -/

open LineBundles (two two_cover im_ne)

/-- The part of the circle at the angles between `a` and `b`. -/
lemma arc_connected {a b : ℝ} (h : a < b) : IsConnected (Circle.exp '' Set.Ioo a b) :=
  (isConnected_Ioo h).image _ Circle.exp.continuous.continuousOn

lemma exp_ne_one {t : ℝ} (h₀ : 0 < t) (h₁ : t < 2 * Real.pi) : Circle.exp t ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have pi := Real.pi_pos
  have a : (0 : ℝ) < n := by by_contra h'; nlinarith
  have b : (n : ℝ) < 1 := by by_contra h'; nlinarith
  have a' : 0 < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

lemma two_zero : (two 0 : Set Circle) = Circle.exp '' Set.Ioo 0 (2 * Real.pi) := by
  ext z
  constructor
  · intro hz
    have hz : z ≠ 1 := hz
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have pi := Real.two_pi_pos
    refine ⟨toIcoMod pi 0 t, ⟨lt_of_le_of_ne (toIcoMod_mem_Ico pi 0 t).1 fun h => hz ?_,
      by simpa using (toIcoMod_mem_Ico pi 0 t).2⟩, ?_⟩
    · have := self_sub_toIcoDiv_zsmul pi 0 t
      rw [← h] at this
      exact Circle.exp_eq_one.2 ⟨toIcoDiv pi 0 t, by rw [← zsmul_eq_mul]; linarith⟩
    · rw [← self_sub_toIcoDiv_zsmul, Circle.exp_sub, zsmul_eq_mul,
        Circle.exp_int_mul_two_pi, div_one]
  · rintro ⟨t, ht, rfl⟩
    exact exp_ne_one ht.1 ht.2

lemma exp_neg_pi : Circle.exp (-Real.pi) = -1 := Circle.ext (by simp [Circle.coe_exp])

lemma two_one : (two 1 : Set Circle) = Circle.exp '' Set.Ioo (-Real.pi) Real.pi := by
  have key (z : Circle) : z ∈ two 1 ↔ -z ∈ two 0 := by
    change z ≠ -1 ↔ -z ≠ 1
    exact not_congr neg_eq_iff_eq_neg.symm
  ext z
  rw [SetLike.mem_coe, key, ← SetLike.mem_coe, two_zero]
  have e (t : ℝ) : Circle.exp (t - Real.pi) = -Circle.exp t := by
    rw [sub_eq_add_neg, Circle.exp_add, exp_neg_pi, mul_neg_one]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t - Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [e, h, neg_neg]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t + Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have := e (t + Real.pi)
    rw [add_sub_cancel_right] at this
    rw [this, neg_neg]

lemma two_good : Good two := ⟨two_cover, fun i => by
  have pi := Real.pi_pos
  fin_cases i
  · exact two_zero ▸ arc_connected (by linarith)
  · exact two_one ▸ arc_connected (by linarith)⟩

lemma exp_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_im t

/-- The open upper half and the open lower half of the circle. -/
def upper : Opens Circle :=
  ⟨{z | 0 < (z : ℂ).im}, isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtypeVal)⟩

@[inherit_doc upper] def lower : Opens Circle :=
  ⟨{z | (z : ℂ).im < 0}, isOpen_lt (Complex.continuous_im.comp continuous_subtypeVal) continuous_const⟩

/-- A point of the circle has an angle in `(-π, π]`. -/
lemma exists_angle (z : Circle) : ∃ t, -Real.pi < t ∧ t ≤ Real.pi ∧ Circle.exp t = z :=
  ⟨Complex.arg z, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, Circle.exp_arg z⟩

lemma upper_eq : (upper : Set Circle) = Circle.exp '' Set.Ioo 0 Real.pi := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, h₁, h₂, rfl⟩ := exists_angle z
    have hz : 0 < Real.sin t := exp_im t ▸ hz
    have h₀ : 0 < t := by
      by_contra h
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) h₁.le) (not_le.2 hz)
    refine ⟨t, ⟨h₀, lt_of_le_of_ne h₂ ?_⟩, rfl⟩
    rintro rfl
    simp at hz
  · rintro ⟨t, ht, rfl⟩
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).trans_eq (exp_im t).symm

lemma lower_eq : (lower : Set Circle) = Circle.exp '' Set.Ioo (-Real.pi) 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, h₁, h₂, rfl⟩ := exists_angle z
    have hz : Real.sin t < 0 := exp_im t ▸ hz
    refine ⟨t, ⟨h₁, ?_⟩, rfl⟩
    by_contra h
    exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 h) h₂) (not_le.2 hz)
  · rintro ⟨t, ht, rfl⟩
    exact (exp_im t).trans_lt (Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1)

/-- The intersection of the two arcs consists of the two halves. -/
lemma two_inter : two 0 ⊓ two 1 = upper ⊔ lower := by
  ext z
  constructor
  · intro hz
    exact (lt_or_gt_of_ne (im_ne hz.1 hz.2)).symm
  · intro hz
    have h : (z : ℂ).im ≠ 0 := hz.elim (fun h => (show 0 < (z : ℂ).im from h).ne')
      fun h => (show (z : ℂ).im < 0 from h).ne
    constructor <;> (rintro rfl; exact h (by simp))

lemma halves_disjoint : Disjoint (upper : Set Circle) lower :=
  Set.disjoint_left.2 fun _ h h' => lt_asymm (show (0 : ℝ) < _ from h) h'

lemma upper_connected : IsConnected (upper : Set Circle) := upper_eq ▸ arc_connected Real.pi_pos

lemma lower_connected : IsConnected (lower : Set Circle) :=
  lower_eq ▸ arc_connected (neg_lt_zero.2 Real.pi_pos)

/-! ### Two overlapping intervals -/

/-- The intervals `(a, c)` and `(b, d)` in the interval `(a, d)`. -/
def intervals (a b c d : ℝ) : Fin 2 → Opens (Set.Ioo a d) :=
  ![⟨{x | x.1 < c}, isOpen_lt continuous_subtypeVal continuous_const⟩,
    ⟨{x | b < x.1}, isOpen_lt continuous_const continuous_subtypeVal⟩]

section
variable {a b c d : ℝ}

lemma part_connected {s : Set (Set.Ioo a d)} {u v : ℝ} (huv : u < v)
    (h : Subtype.val '' s = Set.Ioo u v) : IsConnected s := by
  have hc := isConnected_Ioo huv
  rw [← h] at hc
  exact ⟨hc.nonempty.of_image, Topology.IsInducing.subtypeVal.isPreconnected_image.1 hc.2⟩

variable (hab : a < b) (hbc : b < c) (hcd : c < d)
include hab hbc hcd

lemma intervals_good : Good (intervals a b c d) := by
  refine ⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 ?_, fun i => ?_⟩
  · rcases lt_or_ge x.1 c with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, hbc.trans_le h⟩
  · fin_cases i
    · refine part_connected (hab.trans hbc) (Set.ext fun x => ⟨?_, fun h => ?_⟩)
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
      · exact ⟨⟨x, h.1, h.2.trans hcd⟩, h.2, rfl⟩
    · refine part_connected (hbc.trans hcd) (Set.ext fun x => ⟨?_, fun h => ?_⟩)
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2.2⟩
      · exact ⟨⟨x, hab.trans h.1, h.2⟩, h.1, rfl⟩

lemma intervals_inter :
    IsConnected ((intervals a b c d 0 ⊓ intervals a b c d 1 : Opens _) : Set (Set.Ioo a d)) := by
  refine part_connected hbc (Set.ext fun x => ⟨?_, fun h => ?_⟩)
  · rintro ⟨y, hy, rfl⟩; exact ⟨hy.2, hy.1⟩
  · exact ⟨⟨x, hab.trans h.1, h.2.trans hcd⟩, ⟨h.2, h.1⟩, rfl⟩

end

/-! ### The refutation -/

/-- A group in which every element is `0` is not isomorphic to `ℤ`. -/
lemma not_int {K L : Type} [AddCommGroup K] [AddCommGroup L] (hK : ∀ c : K, c = 0) (e : L ≃+ ℤ)
    (i : L ≃+ K) : False := by
  have : (1 : ℤ) = 0 := (e.symm.trans i).injective ((hK _).trans (hK _).symm)
  exact one_ne_zero this

lemma circle_good : Good fun _ : Fin 1 => (⊤ : Opens Circle) := by
  refine ⟨iSup_const, fun _ => ?_⟩
  have : IsConnected (Set.range Circle.exp) := isConnected_range Circle.exp.continuous
  rwa [Circle.exp_surjective.range_eq] at this

/-- The circle itself together with one arc. -/
noncomputable def whole : Fin 2 → Opens Circle := ![⊤, two 0]

lemma whole_good : Good whole := by
  refine ⟨top_le_iff.1 (le_iSup whole 0), fun i => ?_⟩
  fin_cases i
  · exact circle_good.2 0
  · exact two_good.2 0

lemma whole_inter : whole 0 ⊓ whole 1 = two 0 := top_inf_eq _

/-- What is true: if all intersections are empty or connected, the pattern alone decides. -/
theorem pattern_decides {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {U : Fin m → Opens X} {V : Fin m → Opens Y}
    (hU : ∀ (n : ℕ) (i : Fin (n + 1) → Fin m),
      (inter U i : Set X) = ∅ ∨ IsConnected (inter U i : Set X))
    (hV : ∀ (n : ℕ) (i : Fin (n + 1) → Fin m),
      (inter V i : Set Y) = ∅ ∨ IsConnected (inter V i : Set Y))
    (h : SamePattern U V) : Nonempty (H1 U ≃+ H1 V) := by
  obtain ⟨e⟩ := Nerve.exists_iso ℤ hU 1
  obtain ⟨e'⟩ := Nerve.exists_iso ℤ hV 1
  have : Nerve.nerve U = Nerve.nerve V := by
    have hf : (Nerve.nerve U).faces = (Nerve.nerve V).faces :=
      Set.ext fun I => and_congr_right fun hI => h I hI
    revert hf
    generalize Nerve.nerve U = K
    generalize Nerve.nerve V = L
    cases K; cases L
    rintro rfl
    rfl
  rw [this] at e
  exact ⟨e.trans e'.symm⟩

/-- `top.choices.false-any-cover.witness`. -/
theorem witness :
    -- both parts of the claim are false, the second one also for the covers of the circle alone
    ¬ SpaceClaim ∧ ¬ PatternClaim ∧ ¬ PatternClaimFor Circle ∧
    -- the circle covered by itself has the group `0`
    ((Good fun _ : Fin 1 => (⊤ : Opens Circle)) ∧
      ∀ c : H1 fun _ : Fin 1 => (⊤ : Opens Circle), c = 0) ∧
    -- any two connected sets whose intersection consists of two connected parts have the group `ℤ`
    (∀ (X : Type) [TopologicalSpace X] (U : Fin 2 → Opens X), (∀ i, IsConnected (U i : Set X)) →
      ∀ P Q : Opens X, IsConnected (P : Set X) → IsConnected (Q : Set X) →
      Disjoint (P : Set X) Q → U 0 ⊓ U 1 = P ⊔ Q →
      ∃ e : H1 U ≃+ ℤ, ∀ (f : Z1 (constantSheaf X ℤ) U) (x y : X) (_ : x ∈ P) (_ : y ∈ Q)
        (hx : x ∈ U 0 ⊓ U 1) (hy : y ∈ U 0 ⊓ U 1),
        e (cls _ U f) = (f.1 0 1).1 ⟨x, hx⟩ - (f.1 0 1).1 ⟨y, hy⟩) ∧
    -- two such arcs on the circle
    (Good two ∧ IsConnected (upper : Set Circle) ∧ IsConnected (lower : Set Circle) ∧
      Disjoint (upper : Set Circle) lower ∧ two 0 ⊓ two 1 = upper ⊔ lower) ∧
    -- two overlapping intervals have the same pattern and the group `0`
    ∀ a b c d : ℝ, a < b → b < c → c < d → Good (intervals a b c d) ∧
      SamePattern two (intervals a b c d) ∧ ∀ x : H1 (intervals a b c d), x = 0 := by
  obtain ⟨e, -⟩ := two_parts two_good.2 upper_connected lower_connected halves_disjoint two_inter
  have meet : ∃ x, x ∈ two 0 ⊓ two 1 := by
    obtain ⟨x, hx⟩ := upper_connected.nonempty
    exact ⟨x, two_inter ▸ Or.inl hx⟩
  have int (a b c d : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      Good (intervals a b c d) ∧ SamePattern two (intervals a b c d) ∧
        ∀ x : H1 (intervals a b c d), x = 0 :=
    ⟨intervals_good hab hbc hcd, pattern_two meet (intervals_inter hab hbc hcd).nonempty,
      one_part (intervals_inter hab hbc hcd)⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ⟨circle_good, one_set _⟩,
    fun X _ U hU P Q hP hQ dis hPQ => two_parts hU hP hQ dis hPQ,
    ⟨two_good, upper_connected, lower_connected, halves_disjoint, two_inter⟩, int⟩
  · obtain ⟨i⟩ := h _ _ _ _ _ two_good circle_good
    exact not_int (one_set _) e i
  · obtain ⟨g, p, z⟩ := int 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨i⟩ := h _ _ _ _ _ two_good g p
    exact not_int z e i
  · have hc : IsConnected ((whole 0 ⊓ whole 1 : Opens Circle) : Set Circle) :=
      whole_inter ▸ two_good.2 0
    obtain ⟨i⟩ := h _ _ _ two_good whole_good (pattern_two meet hc.nonempty)
    exact not_int (one_part hc) e i

end Arche.Lessons.LocalChoices.AnyCover
