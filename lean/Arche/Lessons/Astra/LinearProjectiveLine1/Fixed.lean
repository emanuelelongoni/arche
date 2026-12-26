import Arche.Lessons.CertFour.LinIwasawa.Line
namespace Arche.Lessons.Astra.LinearProjectiveLine1.Fixed
open Matrix OnePoint Arche.Lessons.CertFour.LinIwasawa.Line
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups

variable {F : Type*} [Field F] [DecidableEq F]

def Fix (A : GL (Fin 2) F) (x : OnePoint F) := mk A • x = x
def Two {X : Type*} (f : X → Prop) := ∃ x y, x ≠ y ∧ ∀ z, f z ↔ z = x ∨ z = y
def OneOnly {X : Type*} (f : X → Prop) := ∃! x, f x
def AtMostTwo {X : Type*} (f : X → Prop) := ∃ x y, ∀ z, f z → z = x ∨ z = y

theorem coord (A : GL (Fin 2) F) (z : F) :
    Fix A z ↔ A 1 0*z^2 + (A 1 1 - A 0 0)*z - A 0 1 = 0 := by
  rw [Fix, mk_smul, ← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  simp [GeneralLinearGroup.fixpointPolynomial]

def point (v : Fin 2 → F) (h : v ≠ 0) :=
  (equivProjectivization F).symm (Projectivization.mk F v h)

theorem eigen (A : GL (Fin 2) F) (v : Fin 2 → F) (h : v ≠ 0) :
    Fix A (point v h) ↔ ∃ t : F, t ≠ 0 ∧ A.val *ᵥ v = t • v := by
  rw [Fix, mk_smul, ← (equivProjectivization F).injective.eq_iff,
    equivProjectivization_smul, point, Equiv.apply_symm_apply, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.ne_zero, hu.symm⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨Units.mk0 t ht, he.symm⟩


def Delta (A : GL (Fin 2) F) : F :=
  (A 0 0 + A 1 1)^2 - 4*(A 0 0*A 1 1 - A 0 1*A 1 0)

private lemma atMost {X : Type*} [Nonempty X] {f : X → Prop}
    (h : Two f ∨ OneOnly f ∨ ∀ x, ¬ f x) : AtMostTwo f := by
  rcases h with ⟨x,y,_,h⟩|⟨x,_,h⟩|h
  · exact ⟨x,y,fun z => (h z).mp⟩
  · exact ⟨x,x,fun z hz => Or.inl (h z hz)⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,x,fun z hz => (h z hz).elim⟩

private theorem quadBound (A : GL (Fin 2) F) (hg : mk A ≠ 1) : AtMostTwo (Fix A) := by
  by_cases hc : A 1 0 = 0
  · by_cases hd : A 1 1 = A 0 0
    · have hb : A 0 1 ≠ 0 := by
        intro hb
        apply hg
        apply eq_one_of_fix ((fix_infty A).mpr hc)
        · exact (coord A 0).mpr (by simp [hc, hd, hb])
        · exact (coord A 1).mpr (by simp [hc, hd, hb])
      refine ⟨∞,∞,?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe z => simp [coord, hc, hd, hb]
    · refine ⟨∞,↑(A 0 1 / (A 1 1 - A 0 0)),?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe z =>
        intro hz
        right
        rw [coe_eq_coe, eq_div_iff (sub_ne_zero.mpr hd), mul_comm]
        simpa [hc, sub_eq_zero] using (coord A z).mp hz
  · by_cases hx : ∃ x : F, Fix A x
    · obtain ⟨x,hx⟩ := hx
      refine ⟨↑x,↑((A 0 0 - A 1 1)/A 1 0 - x),?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp [Fix, fix_infty, hc]
      | coe z =>
        intro hz
        by_cases he : z = x
        · exact Or.inl (by rw [he])
        right
        rw [coe_eq_coe, eq_sub_iff_add_eq, eq_div_iff hc]
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (z-x)*((z+x)*A 1 0 - (A 0 0 - A 1 1)) = 0 by
          linear_combination (coord A z).mp hz - (coord A x).mp hx)).resolve_left
        exact sub_ne_zero.mpr he
    · refine ⟨∞,∞,?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe z => exact fun hz => (hx ⟨z,hz⟩).elim

theorem quadratic (A : GL (Fin 2) F) :
    (∀ z : F, Fix A z ↔ A 1 0*z^2 + (A 1 1 - A 0 0)*z - A 0 1 = 0) ∧
    (Fix A ∞ ↔ A 1 0 = 0) ∧
    Delta A = (A 1 1 - A 0 0)^2 + 4*A 0 1*A 1 0 ∧
    (mk A ≠ 1 → AtMostTwo (Fix A) ∧ ((2:F) ≠ 0 →
      (IsSquare (Delta A) → Delta A ≠ 0 → Two (Fix A)) ∧
      (Delta A = 0 → OneOnly (Fix A)) ∧
      (¬ IsSquare (Delta A) → ∀ x, ¬ Fix A x))) := by
  have hd : Delta A = (A 1 1 - A 0 0)^2 + 4*A 0 1*A 1 0 := by unfold Delta; ring
  refine ⟨coord A, fix_infty A, hd, fun hg => ⟨quadBound A hg, fun ht => ?_⟩⟩
  have : NeZero (2:F) := ⟨ht⟩
  by_cases hc : A 1 0 = 0
  · simp only [hc, mul_zero, add_zero] at hd
    have sq : IsSquare (Delta A) := ⟨_, hd.trans (pow_two _)⟩
    refine ⟨fun _ hn => ?_, fun hz => ?_, fun h => (h sq).elim⟩
    · have ne : A 1 1 - A 0 0 ≠ 0 := fun h => hn (by rw [hd,h]; simp)
      refine ⟨∞, ↑(A 0 1 / (A 1 1 - A 0 0)), infty_ne_coe _, ?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp [Fix, fix_infty, hc]
      | coe z =>
        simp [coord, hc, sub_eq_zero, eq_div_iff ne, mul_comm]
    · have h : A 1 1 - A 0 0 = 0 := sq_eq_zero_iff.mp (hd.symm.trans hz)
      refine ⟨∞,(fix_infty A).mpr hc,?_⟩
      intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe z =>
        intro he
        apply False.elim
        apply hg
        have hb := (coord A z).mp he
        simp [hc,h] at hb
        apply eq_one_of_fix ((fix_infty A).mpr hc)
        · exact (coord A 0).mpr (by simp [hc,h,hb])
        · exact (coord A 1).mpr (by simp [hc,h,hb])
  · have roots (s : F) (hs : Delta A = s*s) (x : OnePoint F) :
        Fix A x ↔ x = ↑((-(A 1 1 - A 0 0) + s)/(2*A 1 0)) ∨
          x = ↑((-(A 1 1 - A 0 0) - s)/(2*A 1 0)) := by
      induction x using OnePoint.rec with
      | infty => simp [Fix,fix_infty,hc]
      | coe x =>
        have hh : discrim (A 1 0) (A 1 1 - A 0 0) (-A 0 1) = s*s := by
          rw [← hs,hd]; unfold discrim; ring
        simpa only [coord, coe_eq_coe, pow_two, sub_eq_add_neg] using
          (quadratic_eq_zero_iff hc hh x)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s,hs⟩ hn
      refine ⟨_,_,?_,roots s hs⟩
      intro he
      have e := (div_left_inj₀ (mul_ne_zero ht hc)).mp (coe_eq_coe.mp he)
      have hz : 2*s = 0 := by linear_combination e
      exact hn (by rw [hs,(mul_eq_zero.mp hz).resolve_left ht,zero_mul])
    · intro hz
      have r := roots 0 (by simp [hz])
      simp only [add_zero,sub_zero,or_self] at r
      exact ⟨_, (r _).mpr rfl,fun x => (r x).mp⟩
    · intro hn x hx
      induction x using OnePoint.rec with
      | infty => exact hc ((fix_infty A).mp hx)
      | coe x =>
        apply hn
        refine ⟨2*A 1 0*x + (A 1 1 - A 0 0), ?_⟩
        rw [hd]
        linear_combination -4*A 1 0 * (coord A x).mp hx

def Root (A : GL (Fin 2) F) (t : F) :=
  t^2 - (A 0 0 + A 1 1)*t + (A 0 0*A 1 1 - A 0 1*A 1 0) = 0

def E (A : GL (Fin 2) F) (t : F) (x : OnePoint F) :=
  ∃ (v : Fin 2 → F) (hv : v ≠ 0), point v hv = x ∧ A.val *ᵥ v = t • v

omit [DecidableEq F] in
private lemma has (A : GL (Fin 2) F) (t : F) :
    Root A t ↔ Module.End.HasEigenvalue A.val.mulVecLin t := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_fin_two]
  simp [Polynomial.IsRoot, Root, trace, Fin.sum_univ_two, det_fin_two]

private lemma E.root {A : GL (Fin 2) F} {x : OnePoint F} {t : F} (h : E A t x) :
    Root A t := by
  obtain ⟨v,hv,_,he⟩ := h
  exact (has A t).mpr (Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩)

private lemma E.fixed {A : GL (Fin 2) F} {x : OnePoint F} {t : F} (h : E A t x) :
    Fix A x := by
  have hr := h.root
  obtain ⟨v,hv,rfl,he⟩ := h
  apply (eigen A v hv).mpr
  refine ⟨t,?_,he⟩
  rintro rfl
  exact det_ne A (by simpa [Root] using hr)

private lemma ofFixed (A : GL (Fin 2) F) (x : OnePoint F) (h : Fix A x) : ∃ t, E A t x := by
  have hpt : ∃ (v : Fin 2 → F) (hv : v ≠ 0), point v hv = x := by
    induction x using OnePoint.rec with
    | infty =>
      exact ⟨![1,0],by simp, (equivProjectivization F).symm_apply_apply ∞⟩
    | coe x =>
      exact ⟨![x,1],by simp, (equivProjectivization F).symm_apply_apply x⟩
  obtain ⟨v,hv,rfl⟩ := hpt
  obtain ⟨t,-,he⟩ := (eigen A v hv).mp h
  exact ⟨t,v,hv,rfl,he⟩

private lemma ofRoot {A : GL (Fin 2) F} {t : F} (h : Root A t) : ∃ x, E A t x := by
  obtain ⟨v,hv⟩ := ((has A t).mp h).exists_hasEigenvector
  exact ⟨_,v,hv.2,rfl,hv.apply_eq_smul⟩

private lemma sameValue {A : GL (Fin 2) F} {x : OnePoint F} {t u : F}
    (h : E A t x) (g : E A u x) : t = u := by
  obtain ⟨v,hv,rfl,he⟩ := h
  obtain ⟨w,hw,hwv,hg⟩ := g
  have eq := (equivProjectivization F).symm.injective hwv
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F w v hw hv).mp eq

  apply smul_left_injective F hw
  change t • w = u • w
  rw [← hg, ← ha, mulVec_smul, he, smul_comm]

private lemma samePoint {A : GL (Fin 2) F} (hn : mk A ≠ 1) {x y : OnePoint F} {t : F}
    (h : E A t x) (g : E A t y) : x = y := by
  obtain ⟨v,hv,rfl,he⟩ := h
  obtain ⟨w,hw,rfl,hg⟩ := g
  by_contra hne
  have li : LinearIndependent F ![v,w] := by
    rw [← Projectivization.independent_mk_iff_LinearIndependent hv hw,
      Projectivization.independent_pair_iff_ne]
    exact fun e => hne (congrArg (equivProjectivization F).symm e)
  have top : Submodule.span F (Set.range ![v,w]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp)
  have full : (⊤ : Submodule F (Fin 2 → F)) ≤ Module.End.eigenspace A.val.mulVecLin t := by
    rw [← top]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    fin_cases i
    · exact he
    · exact hg
  have each (z : OnePoint F) : Fix A z := by
    have claim (u : Fin 2 → F) (hu : u ≠ 0) : Fix A (point u hu) :=
      E.fixed (t := t) ⟨u,hu,rfl,Module.End.mem_eigenspace_iff.mp (full (Submodule.mem_top))⟩
    induction z using OnePoint.rec with
    | infty => simpa [point] using claim ![1,0] (by simp)
    | coe z => simpa [point] using claim ![z,1] (by simp)
  exact hn (eq_one_of_fix (each ∞) (each (0:F)) (each (1:F)))


def Diagonalizable (B : GL (Fin 2) F) := ∃ b : Module.Basis (Fin 2) F (Fin 2 → F),
  ∀ i, ∃ t : F, B.val *ᵥ b i = t • b i

private theorem noBasis {A : GL (Fin 2) F} (h : OneOnly (Fix A))
    (B : GL (Fin 2) F) (hb : mk B = mk A) : ¬ Diagonalizable B := by
  rintro ⟨b,hb'⟩
  have fixed (i : Fin 2) : Fix A (point (b i) (b.ne_zero i)) := by
    rw [Fix, ← hb]
    obtain ⟨t,ht⟩ := hb' i
    exact E.fixed (A := B) (t := t) ⟨b i,b.ne_zero i,rfl,ht⟩
  have he := (equivProjectivization F).symm.injective (ExistsUnique.unique h (fixed 0) (fixed 1))
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he
  exact (linearIndependent_fin2.mp b.linearIndependent).2 a ha

/-- If t is a root then the characteristic polynomial splits, even in
characteristic two. The repeated-root case is t = trace - t. -/
theorem eigenlines (A : GL (Fin 2) F) :
    (∀ (v : Fin 2 → F) (h : v ≠ 0), Fix A (point v h) ↔
      ∃ t : F, t ≠ 0 ∧ A.val *ᵥ v = t • v) ∧
    (∀ t, Root A t ↔ A.val.charpoly.IsRoot t) ∧
    (mk A ≠ 1 → AtMostTwo (Fix A) ∧
      ((∃ t u, Root A t ∧ Root A u ∧ t ≠ u) → Two (Fix A)) ∧
      ((∃ t, Root A t ∧ t = A 0 0 + A 1 1 - t) →
        OneOnly (Fix A) ∧ ∀ B : GL (Fin 2) F, mk B = mk A → ¬ Diagonalizable B) ∧
      ((∀ t, ¬ Root A t) → ∀ z, ¬ Fix A z)) := by
  refine ⟨eigen A, fun t => ?_, fun hn => ?_⟩
  · rw [has, Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin]
  have split {t : F} (ht : Root A t) (u : F) :
      Root A u ↔ u = t ∨ u = A 0 0 + A 1 1 - t := by
    unfold Root at *
    rw [show u^2 - (A 0 0 + A 1 1)*u + (A 0 0*A 1 1 - A 0 1*A 1 0) =
      (u-t)*(u-(A 0 0+A 1 1-t)) by linear_combination ht, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have two (t u : F) (ht : Root A t) (hu : Root A u) (hne : t ≠ u) : Two (Fix A) := by
    obtain ⟨x,hx⟩ := ofRoot ht
    obtain ⟨y,hy⟩ := ofRoot hu
    have hu' := ((split ht u).mp hu).resolve_left hne.symm
    refine ⟨x,y,fun h => hne (sameValue (h ▸ hx) hy),fun z => ⟨fun hz => ?_,?_⟩⟩
    · obtain ⟨r,hr⟩ := ofFixed A z hz
      rcases (split ht r).mp hr.root with h|h
      · exact Or.inl (samePoint hn (h ▸ hr) hx)
      · exact Or.inr (samePoint hn ((h.trans hu'.symm) ▸ hr) hy)
    · rintro (rfl|rfl)
      · exact hx.fixed
      · exact hy.fixed
  have one (t : F) (ht : Root A t) (he : t = A 0 0 + A 1 1 - t) : OneOnly (Fix A) := by
    obtain ⟨x,hx⟩ := ofRoot ht
    refine ⟨x,hx.fixed,fun y hy => ?_⟩
    obtain ⟨u,hu⟩ := ofFixed A y hy
    have hut : u = t := ((split ht u).mp hu.root).elim id (fun e => e.trans he.symm)
    exact samePoint hn (hut ▸ hu) hx
  have none (h : ∀ t, ¬ Root A t) (z : OnePoint F) (hz : Fix A z) : False := by
    obtain ⟨t,ht⟩ := ofFixed A z hz
    exact h t ht.root
  refine ⟨?_,?_,?_,none⟩
  · apply atMost
    by_cases h : ∃ t, Root A t
    · obtain ⟨t,ht⟩ := h
      by_cases he : t = A 0 0 + A 1 1 - t
      · exact Or.inr (Or.inl (one t ht he))
      · exact Or.inl (two t _ ht ((split ht _).mpr (.inr rfl)) he)
    · exact Or.inr (Or.inr (none (not_exists.mp h)))
  · rintro ⟨t,u,ht,hu,hne⟩
    exact two t u ht hu hne
  · rintro ⟨t,ht,he⟩
    exact ⟨one t ht he, noBasis (one t ht he)⟩

end Arche.Lessons.Astra.LinearProjectiveLine1.Fixed
