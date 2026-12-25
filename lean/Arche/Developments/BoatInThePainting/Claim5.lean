import Arche.Developments.BoatInThePainting.Claim4
import Arche.Lessons.First.G1Affine.Determined
import Arche.Lessons.First.G1Infinity.Harmonic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.infinity.frames.boat-in-the-painting`: the table of "An old
friend", and the number of projective maps of the plane over a field with 3 elements.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`. `Independent K P` says
that the points `P_0, ..., P_n` are affinely independent, `HasDim K V n` that the dimension is `n`.
`OnLine p q r` says that three points of a projective space lie on one line.
-/

namespace Arche.Developments.BoatInThePainting.Claim5

open Module
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Frames (IsAffine HasDim Independent)
open Arche.Lessons.First.G1Affine.Determined (determined)
open Arche.Lessons.First.G1Infinity.AffineMaps (IsProjective)
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt finrank_sup eq_sup incl)
open Arche.Lessons.First.G1Infinity.Harmonic (OnLine indep3)
open Claim4 (IsFrame frames exists_frame)

/-- The map `f` is a shift of `X`: it adds the same vector to every point. -/
def IsShift (V : Type*) {X : Type*} [AddCommGroup V] [AddTorsor V X] (f : X → X) : Prop :=
  ∃ v : V, ∀ P, f P = v +ᵥ P

section Plane
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- In a plane three points have linearly independent vectors if and only if they are not on one
line. -/
theorem independent_iff (hW : finrank K W = 3) (q : Fin 3 → ℙ K W) :
    (∃ v : Fin 3 → W, (∀ i, IsPt (q i) (v i)) ∧ LinearIndependent K v) ↔
      ¬ OnLine (q 0) (q 1) (q 2) := by
  constructor
  · rintro ⟨v, hv, h⟩ ⟨L, hL, h0, h1, h2⟩
    have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
    have hm : ∀ i, v i ∈ L := fun i => by
      fin_cases i
      · exact ((hv 0).le_iff L).1 h0
      · exact ((hv 1).le_iff L).1 h1
      · exact ((hv 2).le_iff L).1 h2
    have h3 : LinearIndependent K fun i => (⟨v i, hm i⟩ : L) :=
      LinearIndependent.of_comp L.subtype h
    have := h3.fintype_card_le_finrank
    rw [hL, Fintype.card_fin] at this
    omega
  · intro h
    choose v hv using fun i => IsPt.exists (q i)
    refine ⟨v, hv, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
    obtain ⟨h0, h1, h2⟩ := indep3 hW (hv 0) (hv 1) (hv 2) h
      (by simpa [Fin.sum_univ_three] using hg)
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- In a plane a frame consists of four points of which no three are on one line. -/
theorem isFrame_plane (hW : finrank K W = 3) (p : Fin (2 + 2) → ℙ K W) :
    IsFrame p ↔ ¬ OnLine (p 0) (p 1) (p 2) ∧ ¬ OnLine (p 0) (p 1) (p 3) ∧
      ¬ OnLine (p 0) (p 2) (p 3) ∧ ¬ OnLine (p 1) (p 2) (p 3) := by
  have h := fun j : Fin 4 => independent_iff hW fun i => p (j.succAbove i)
  refine (forall_congr' h).trans ⟨fun k => ⟨k 3, k 2, k 1, k 0⟩, ?_⟩
  rintro ⟨h3, h2, h1, h0⟩ j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The line through two different points. -/
def line (p q : ℙ K W) : Set (ℙ K W) := {r | r.submodule ≤ p.submodule ⊔ q.submodule}

theorem onLine_iff {p q : ℙ K W} (h : p ≠ q) (r : ℙ K W) : OnLine p q r ↔ r ∈ line p q := by
  constructor
  · rintro ⟨L, hL, hp, hq, hr⟩
    change r.submodule ≤ _
    rw [← eq_sup hL hp hq h]
    exact hr
  · exact fun hr => ⟨_, finrank_sup h, le_sup_left, le_sup_right, hr⟩

theorem left_mem (p q : ℙ K W) : p ∈ line p q :=
  (le_sup_left : p.submodule ≤ p.submodule ⊔ q.submodule)

theorem right_mem (p q : ℙ K W) : q ∈ line p q :=
  (le_sup_right : q.submodule ≤ p.submodule ⊔ q.submodule)

/-- Two points on two lines are equal, if some point is on only one of the lines. -/
theorem meet {p q p' q' s t r : ℙ K W} (h : p ≠ q) (h' : p' ≠ q') (hs : s ∈ line p q)
    (hs' : s ∈ line p' q') (ht : t ∈ line p q) (ht' : t ∈ line p' q') (hr : r ∈ line p q)
    (hr' : r ∉ line p' q') : s = t := by
  by_contra n
  have h1 := eq_sup (finrank_sup h) hs ht n
  have h2 := eq_sup (finrank_sup h') hs' ht' n
  refine hr' ?_
  change r.submodule ≤ _
  rw [h2, ← h1]
  exact hr

/-- Three points that are not on one line are different. -/
theorem different (hW : finrank K W = 3) {p q r : ℙ K W} (h : ¬ OnLine p q r) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨u, hu⟩ := IsPt.exists p
  obtain ⟨v, hv⟩ := IsPt.exists q
  obtain ⟨w, hw⟩ := IsPt.exists r
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := indep3 hW hu hu hw h (r := 1) (s := -1) (t := 0) (by module)
    exact one_ne_zero this.1
  · have := indep3 hW hu hv hu h (r := 1) (s := 0) (t := -1) (by module)
    exact one_ne_zero this.1
  · have := indep3 hW hu hv hv h (r := 0) (s := 1) (t := -1) (by module)
    exact one_ne_zero this.2.1

end Plane

section Count

/-- Choose first `a`, and then `b` in `m` ways: the number of pairs. -/
theorem card_step {α β : Type*} [Finite α] [Finite β] (P : α → Prop) (Q : α → β → Prop) (m : ℕ)
    (h : ∀ a, P a → Nat.card {b // Q a b} = m) :
    Nat.card {x : α × β // P x.1 ∧ Q x.1 x.2} = Nat.card {a // P a} * m := by
  have : Fintype {a // P a} := Fintype.ofFinite _
  let e : {x : α × β // P x.1 ∧ Q x.1 x.2} ≃ Σ a : {a // P a}, {b // Q a.1 b} :=
    { toFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun a _ => h a.1 a.2]
  simp [Nat.card_eq_fintype_card]

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- A line over the field with 3 elements has 4 points. -/
theorem card_line (hK : Nat.card K = 3) {p q : ℙ K W} (h : p ≠ q) : (line p q).ncard = 4 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have h1 : line p q = Set.range (incl (p.submodule ⊔ q.submodule)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨w, hw⟩ := IsPt.exists r
      have hm := (hw.le_iff _).1 hr
      have h0 : (⟨w, hm⟩ : ↥(p.submodule ⊔ q.submodule)) ≠ 0 := fun h0 =>
        hw.ne_zero (congrArg Subtype.val h0)
      refine ⟨.mk K _ h0, ?_⟩
      exact (IsPt.incl ⟨h0, rfl⟩).eq hw
    · rintro ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := IsPt.exists s
      exact (hu.incl.le_iff _).2 u.2
  have hinj : Function.Injective (incl (K := K) (W := W) (p.submodule ⊔ q.submodule)) :=
    Projectivization.map_injective _ _
  rw [h1, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective _ hinj),
    Projectivization.card_of_finrank_two _ _ (finrank_sup h), hK]

variable (hK : Nat.card K = 3) (hW : finrank K W = 3)
include hK hW

theorem finite_plane : Finite (ℙ K W) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite K
  infer_instance

theorem card_plane : Nat.card (ℙ K W) = 13 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  rw [Projectivization.card_of_finrank K W hW, hK]
  decide

/-- The number of points outside a set. -/
theorem card_outside (s : Set (ℙ K W)) : Nat.card {r // r ∉ s} = 13 - s.ncard := by
  have := finite_plane hK hW
  have h := Set.ncard_add_ncard_compl s
  rw [card_plane hK hW] at h
  have h1 : Nat.card {r // r ∉ s} = sᶜ.ncard := Nat.card_coe_set_eq sᶜ
  omega

theorem card_second (p : ℙ K W) : Nat.card {q // p ≠ q} = 12 := by
  have h := card_outside hK hW {p}
  rw [Set.ncard_singleton] at h
  refine Eq.trans ?_ h
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by simp [eq_comm])

theorem card_third {p q : ℙ K W} (h : p ≠ q) : Nat.card {r // ¬ OnLine p q r} = 9 := by
  have h1 := card_outside hK hW (line p q)
  rw [card_line hK h] at h1
  refine Eq.trans ?_ h1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun r => not_congr (onLine_iff h r))

/-- The three lines through two of three points have `3 + 3 · 2 = 9` points together. -/
theorem card_three_lines {p q r : ℙ K W} (h : ¬ OnLine p q r) :
    {s | OnLine p q s ∨ OnLine p r s ∨ OnLine q r s}.ncard = 9 := by
  have := finite_plane hK hW
  obtain ⟨hpq, hpr, hqr⟩ := different hW h
  have hr : r ∉ line p q := fun hr => h ((onLine_iff hpq r).2 hr)
  have e : {s | OnLine p q s ∨ OnLine p r s ∨ OnLine q r s} =
      (line p q ∪ line p r) ∪ line q r := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, onLine_iff hpq, onLine_iff hpr, onLine_iff hqr,
      or_assoc]
  -- the first two lines have only `p` in common
  have e1 : line p q ∩ line p r = {p} := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact meet hpr hpq h2 h1 (left_mem p r) (left_mem p q) (right_mem p r) hr
    · rintro rfl
      exact ⟨left_mem _ _, left_mem _ _⟩
  have hp : p ∉ line q r := fun hp => by
    refine h ⟨_, finrank_sup hqr, hp, left_mem q r, right_mem q r⟩
  -- the third line meets them in `q` and `r`
  have e2 : (line p q ∪ line p r) ∩ line q r = {q, r} := by
    ext s
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl (meet hpq hqr h1 h2 (right_mem p q) (left_mem q r) (left_mem p q) hp)
      · exact Or.inr (meet hpr hqr h1 h2 (right_mem p r) (right_mem q r) (left_mem p r) hp)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (right_mem _ _), left_mem _ _⟩
      · exact ⟨Or.inr (right_mem _ _), right_mem _ _⟩
  have c1 := Set.ncard_union_add_ncard_inter (line p q) (line p r)
  have c2 := Set.ncard_union_add_ncard_inter (line p q ∪ line p r) (line q r)
  rw [e1, Set.ncard_singleton, card_line hK hpq, card_line hK hpr] at c1
  rw [e2, Set.ncard_pair hqr, card_line hK hqr] at c2
  rw [e]
  omega

theorem card_fourth {p q r : ℙ K W} (h : ¬ OnLine p q r) :
    Nat.card {s // ¬ OnLine p q s ∧ ¬ OnLine p r s ∧ ¬ OnLine q r s} = 4 := by
  have h1 := card_outside hK hW {s | OnLine p q s ∨ OnLine p r s ∨ OnLine q r s}
  rw [card_three_lines hK hW h] at h1
  rw [show 4 = 13 - 9 from rfl, ← h1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s => by simp [not_or])

/-- The number of frames. -/
theorem card_frames : Nat.card {p : Fin (2 + 2) → ℙ K W // IsFrame p} = 13 * 12 * 9 * 4 := by
  have := finite_plane hK hW
  have h1 := card_step (fun _ : ℙ K W => True) (fun p q => p ≠ q) 12
    fun p _ => card_second hK hW p
  have h2 := card_step (fun x : ℙ K W × ℙ K W => True ∧ x.1 ≠ x.2)
    (fun x r => ¬ OnLine x.1 x.2 r) 9 fun x hx => card_third hK hW hx.2
  have h3 := card_step
    (fun x : (ℙ K W × ℙ K W) × ℙ K W => (True ∧ x.1.1 ≠ x.1.2) ∧ ¬ OnLine x.1.1 x.1.2 x.2)
    (fun x s => ¬ OnLine x.1.1 x.1.2 s ∧ ¬ OnLine x.1.1 x.2 s ∧ ¬ OnLine x.1.2 x.2 s) 4
    fun x hx => card_fourth hK hW hx.2
  have h0 : Nat.card {_p : ℙ K W // True} = 13 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).trans (card_plane hK hW)
  rw [h2, h1, h0] at h3
  rw [← h3]
  let e : (Fin (2 + 2) → ℙ K W) ≃ ((ℙ K W × ℙ K W) × ℙ K W) × ℙ K W :=
    { toFun := fun p => (((p 0, p 1), p 2), p 3)
      invFun := fun x => ![x.1.1.1, x.1.1.2, x.1.2, x.2]
      left_inv := fun p => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  refine Nat.card_congr (e.subtypeEquiv fun p => (isFrame_plane hW p).trans ?_)
  exact ⟨fun h => ⟨⟨⟨trivial, (different hW h.1).1⟩, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

omit hK in
/-- There are as many projective maps as frames: choose one frame, and give each map the name of the
frame to which it sends this one. -/
theorem card_maps : Nat.card {g : ℙ K W → ℙ K W // IsProjective g} =
    Nat.card {p : Fin (2 + 2) → ℙ K W // IsFrame p} := by
  obtain ⟨p, hp⟩ := exists_frame (n := 2) hW
  refine Nat.card_congr (Equiv.ofBijective
    (fun g => ⟨fun i => g.1 (p i), hp.map g.2⟩) ⟨fun g g' h => ?_, fun p' => ?_⟩)
  · have h1 := congrArg Subtype.val h
    exact Subtype.ext ((frames hW hW hp (hp.map g'.2)).unique
      ⟨g.2, fun i => congrFun h1 i⟩ ⟨g'.2, fun _ => rfl⟩)
  · obtain ⟨g, ⟨hg, h⟩, -⟩ := frames hW hW hp p'.2
    exact ⟨⟨g, hg⟩, Subtype.ext (funext h)⟩

end Count

/-- The claim `m5`. -/
theorem certificate (K : Type*) [Field K] :
    -- shifts: for two points there is exactly one shift `v`, and exactly one map that is a shift
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X] (P Q : X),
      (∃! v : V, v +ᵥ P = Q) ∧ ∃! f : X → X, IsShift V f ∧ f P = Q) ∧
    -- affine maps between affine spaces of dimension `n`: for two lists of `n + 1` independent
    -- points there is exactly one affine map, and it is bijective; and every bijective affine map
    -- sends such a list to such a list
    (∀ (V X V' X' : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup V']
      [Module K V'] [AddTorsor V' X'] (n : ℕ), HasDim K V n → HasDim K V' n →
      ∀ P : Fin (n + 1) → X, Independent K P →
        (∀ Q : Fin (n + 1) → X', Independent K Q →
          (∃! f : X → X', IsAffine K f ∧ ∀ i, f (P i) = Q i) ∧
          ∀ f : X → X', IsAffine K f → (∀ i, f (P i) = Q i) → Function.Bijective f) ∧
        ∀ f : X → X', IsAffine K f → Function.Bijective f → Independent K fun i => f (P i)) ∧
    -- projective maps between projective spaces of dimension `n`: for two frames there is exactly
    -- one; there are frames, and every projective map sends a frame to a frame
    (∀ (W W' : Type*) [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (n : ℕ),
      finrank K W = n + 1 → finrank K W' = n + 1 →
      (∃ p : Fin (n + 2) → ℙ K W, IsFrame p) ∧ ∀ p : Fin (n + 2) → ℙ K W, IsFrame p →
        (∀ p' : Fin (n + 2) → ℙ K W', IsFrame p' →
          ∃! g : ℙ K W → ℙ K W', IsProjective g ∧ ∀ i, g (p i) = p' i) ∧
        ∀ g : ℙ K W → ℙ K W', IsProjective g → IsFrame fun i => g (p i)) ∧
    -- in a plane a frame consists of four points of which no three are on one line
    (∀ (W : Type*) [AddCommGroup W] [Module K W], finrank K W = 3 → ∀ p : Fin (2 + 2) → ℙ K W,
      IsFrame p ↔ ¬ OnLine (p 0) (p 1) (p 2) ∧ ¬ OnLine (p 0) (p 1) (p 3) ∧
        ¬ OnLine (p 0) (p 2) (p 3) ∧ ¬ OnLine (p 1) (p 2) (p 3)) ∧
    -- now let the field have 3 elements, and take a projective plane over it
    (Nat.card K = 3 → ∀ (W : Type*) [AddCommGroup W] [Module K W], finrank K W = 3 →
      -- 13 points for the first place, 12 for the second
      Nat.card (ℙ K W) = 13 ∧ (∀ p : ℙ K W, Nat.card {q // p ≠ q} = 12) ∧
      -- a line has 4 points, and 9 points are not on the line of the first two
      (∀ p q : ℙ K W, p ≠ q → Nat.card {r // OnLine p q r} = 4 ∧
        Nat.card {r // ¬ OnLine p q r} = 9) ∧
      -- the three lines through two of the first three points have 9 points together, and 4 points
      -- are on none of them
      (∀ p q r : ℙ K W, ¬ OnLine p q r →
        Nat.card {s // OnLine p q s ∨ OnLine p r s ∨ OnLine q r s} = 9 ∧
        Nat.card {s // ¬ OnLine p q s ∧ ¬ OnLine p r s ∧ ¬ OnLine q r s} = 4) ∧
      -- the frames, and the projective maps
      13 * 12 * 9 * 4 = 5616 ∧ Nat.card {p : Fin (2 + 2) → ℙ K W // IsFrame p} = 5616 ∧
      Nat.card {g : ℙ K W → ℙ K W // IsProjective g} = 5616 ∧
      -- this agrees with the order of the group: `GL_3` has `2 · 5616` elements, and there are 2
      -- factors different from `0`
      Nat.card (GL (Fin 3) K) = 2 * 5616 ∧ Nat.card Kˣ = 2) := by
  refine ⟨fun V X _ _ _ P Q => ⟨⟨Q -ᵥ P, vsub_vadd Q P, fun v hv => by rw [← hv, vadd_vsub]⟩,
      fun R => (Q -ᵥ P : V) +ᵥ R, ⟨⟨_, fun _ => rfl⟩, vsub_vadd Q P⟩, ?_⟩,
    fun V X V' X' _ _ _ _ _ _ n hd hd' P hP => ⟨fun Q hQ => ⟨(determined hd hP Q).1,
      fun f hf hfQ => ((determined hd hP Q).2 f hf hfQ).2.2.2 ⟨hQ, hd'⟩⟩,
      fun f hf hb => (((determined hd hP _).2 f hf fun _ => rfl).2.2.1 hb).1⟩,
    fun W W' _ _ _ _ n hW hW' => ⟨exists_frame hW, fun p hp =>
      ⟨fun p' hp' => frames hW hW' hp hp', fun g hg => hp.map hg⟩⟩,
    fun W _ _ hW p => isFrame_plane hW p, fun hK W _ _ hW => ⟨card_plane hK hW, card_second hK hW,
      fun p q h => ⟨?_, card_third hK hW h⟩,
      fun p q r h => ⟨card_three_lines hK hW h, card_fourth hK hW h⟩, by norm_num,
      card_frames hK hW, (card_maps hW).trans (card_frames hK hW), ?_, ?_⟩⟩
  · rintro f ⟨⟨v, hv⟩, h⟩
    funext R
    rw [hv] at h
    rw [hv, ← h, vadd_vsub]
  · rw [← card_line hK h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun r => onLine_iff h r)
  · have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype K := Fintype.ofFinite K
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hK]
    decide
  · have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    rw [Nat.card_units, hK]

end Arche.Developments.BoatInThePainting.Claim5
