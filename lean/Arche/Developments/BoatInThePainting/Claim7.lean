import Arche.Lessons.First.G1Infinity.Lines

set_option autoImplicit false

namespace Arche.Developments.BoatInThePainting.Claim7

open scoped LinearAlgebra.Projectivization
open Projectivization Arche.Lessons.First.G1Infinity.Lines

/-!
Certificate for the claim `m7` of `dev.geo.infinity.frames.boat-in-the-painting`, the pause on the
bijections of a projective line. A projective line is `ℙ(W)` with `dim W = 2`. As in the certificate
of `geo.infinity.lines`, a line of `ℙ(W)` is the set `flat U` of the points in a subspace `U` of
dimension 2, and `KeepsLines f` says that the image of every line is a line.
-/

/-- A projective map comes from a linear bijection. -/
def IsProjective {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (f : ℙ K W → ℙ K W') : Prop :=
  ∃ A : W ≃ₗ[K] W', f = Projectivization.map A.toLinearMap A.injective

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- A projective line has only one line, the set of all its points. -/
theorem only_line (hW : Module.finrank K W = 2) (s : Set (ℙ K W)) :
    IsLine K s ↔ s = Set.univ := by
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  have h : flat (⊤ : Submodule K W) = Set.univ := Set.eq_univ_of_forall fun p => by
    change p.submodule ≤ ⊤
    exact le_top
  constructor
  · rintro ⟨U, hU, rfl⟩
    rw [Submodule.eq_top_of_finrank_eq (hU.trans hW.symm), h]
  · rintro rfl
    exact ⟨⊤, by rw [finrank_top, hW], h.symm⟩

/-- Every bijection sends the only line to itself. -/
theorem keeps (hW : Module.finrank K W = 2) {f : ℙ K W → ℙ K W} (hf : Function.Bijective f) :
    f '' Set.univ = Set.univ ∧ KeepsLines f := by
  have h := Set.image_univ_of_surjective hf.2
  refine ⟨h, fun s hs => ?_⟩
  rw [(only_line hW s).1 hs, h]
  exact (only_line hW _).2 rfl

/-- A projective map of a projective line with three different fixed points is the identity. -/
theorem three_fixed (hW : Module.finrank K W = 2) {f : ℙ K W → ℙ K W} (hf : IsProjective f)
    {P Q R : ℙ K W} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hP : f P = P) (hQ : f Q = Q)
    (hR : f R = R) : f = id := by
  obtain ⟨A, rfl⟩ := hf
  induction P with | h p hp =>
  induction Q with | h q hq =>
  induction R with | h r hr =>
  have hi := (indep_iff hp hq).2 hPQ
  have hspan : ∀ x : W, ∃ a b : K, a • p + b • q = x := fun x => by
    rw [← Submodule.mem_span_pair, ← eq_span (U := ⊤) (by rw [finrank_top, hW]) hi trivial trivial]
    trivial
  rw [map_mk, mk_eq_mk_iff'] at hP hQ hR
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  obtain ⟨c, hc⟩ := hR
  obtain ⟨x, y, rfl⟩ := hspan r
  change a • p = A p at ha
  change b • q = A q at hb
  change c • (x • p + y • q) = A (x • p + y • q) at hc
  -- the third point is neither of the other two, so both of its coefficients are not 0
  have hx : x ≠ 0 := by
    rintro rfl
    exact hQR ((mk_eq_mk_iff' K _ _ _ _).2
      ⟨y⁻¹, by
        have hy : y ≠ 0 := by rintro rfl; simp at hr
        rw [zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hy, one_smul]⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact hPR ((mk_eq_mk_iff' K _ _ _ _).2
      ⟨x⁻¹, by rw [zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hx, one_smul]⟩)
  rw [map_add, map_smul, map_smul, ← ha, ← hb] at hc
  have h0 : ((c - a) * x) • p + ((c - b) * y) • q = 0 := by
    rw [← sub_eq_zero.2 hc]
    module
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi _ _ h0
  have h3 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hx)
  have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hy)
  funext z
  induction z with | h z hz =>
  rw [map_mk, id, mk_eq_mk_iff']
  obtain ⟨s, t, rfl⟩ := hspan z
  refine ⟨c, ?_⟩
  change _ = A (s • p + t • q)
  rw [map_add, map_smul, map_smul, ← ha, ← hb, ← h3, ← h4]
  module

end

open Classical in
/-- A real projective line has infinitely many points other than two given ones. -/
theorem infinite_fixed {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : Module.finrank ℝ W = 2)
    (P Q : ℙ ℝ W) : {R | Equiv.swap P Q R = R}.Infinite := by
  have hinf : (Set.univ : Set (ℙ ℝ W)).Infinite := by
    have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq ℝ W hW
    have h0 : ∀ t : ℝ, b 0 + t • b 1 ≠ 0 := fun t h => by
      have h1 := congrArg (fun x => b.repr x 0) h
      simp at h1
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => mk ℝ _ (h0 t)) ?_
      fun _ => trivial
    intro s t h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have h1 := congrArg (fun x => b.repr x 0) ha
    have h2 := congrArg (fun x => b.repr x 1) ha
    simp at h1 h2
    rw [h1, one_mul] at h2
    exact h2.symm
  refine (hinf.sdiff (Set.toFinite {P, Q})).mono fun R hR => ?_
  have h1 : R ≠ P := fun h => hR.2 (Or.inl h)
  have h2 : R ≠ Q := fun h => hR.2 (Or.inr h)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

open Classical in
/-- The claim `m7`. -/
theorem certificate :
    -- a real projective line has only one line, and every bijection sends it to itself, so that the
    -- condition on lines says nothing
    (∀ {W : Type*} [AddCommGroup W] [Module ℝ W], Module.finrank ℝ W = 2 →
      (∀ s : Set (ℙ ℝ W), IsLine ℝ s ↔ s = Set.univ) ∧
      (∀ f : ℙ ℝ W → ℙ ℝ W, Function.Bijective f → f '' Set.univ = Set.univ ∧ KeepsLines f) ∧
      -- there are two different points; the exchange of any two different points `P`, `Q` is a
      -- bijection that sends the only line to itself, has more than three fixed points (even
      -- infinitely many), is not the identity and is not projective
      (∃ P Q : ℙ ℝ W, P ≠ Q) ∧
      ∀ P Q : ℙ ℝ W, P ≠ Q →
        Function.Bijective (Equiv.swap P Q) ∧
        Equiv.swap P Q '' Set.univ = Set.univ ∧ KeepsLines (Equiv.swap P Q) ∧
        3 < {R | Equiv.swap P Q R = R}.encard ∧ {R | Equiv.swap P Q R = R}.Infinite ∧
        ⇑(Equiv.swap P Q) ≠ id ∧ ¬ IsProjective (Equiv.swap P Q)) ∧
    -- over any field, a projective map of a projective line with three different fixed points is the
    -- identity
    (∀ {K W : Type*} [Field K] [AddCommGroup W] [Module K W], Module.finrank K W = 2 →
      ∀ f : ℙ K W → ℙ K W, IsProjective f → ∀ P Q R : ℙ K W, P ≠ Q → P ≠ R → Q ≠ R →
        f P = P → f Q = Q → f R = R → f = id) := by
  refine ⟨?_, fun hW f hf P Q R hPQ hPR hQR hP hQ hR =>
    three_fixed hW hf hPQ hPR hQR hP hQ hR⟩
  intro W _ _ hW
  refine ⟨only_line hW, fun f hf => keeps hW hf, ?_, fun P Q hPQ => ?_⟩
  · have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq ℝ W hW
    refine ⟨mk ℝ (b 0) (b.ne_zero 0), mk ℝ (b 1) (b.ne_zero 1), fun h => ?_⟩
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have h1 := congrArg (fun x => b.repr x 0) ha
    simp at h1
  have hinf := infinite_fixed hW P Q
  have hid : ⇑(Equiv.swap P Q) ≠ id := fun h => hPQ (by
    have h1 := congrFun h P
    rw [Equiv.swap_apply_left] at h1
    exact h1.symm)
  refine ⟨(Equiv.swap P Q).bijective, (keeps hW (Equiv.swap P Q).bijective).1,
    (keeps hW (Equiv.swap P Q).bijective).2, by rw [hinf.encard_eq]; exact ENat.natCast_lt_top 3, hinf,
    hid, fun hp => ?_⟩
  obtain ⟨t, ht, hc⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
  exact hid (three_fixed hW hp hxy hxz hyz (ht (by simp)) (ht (by simp)) (ht (by simp)))

end Arche.Developments.BoatInThePainting.Claim7
