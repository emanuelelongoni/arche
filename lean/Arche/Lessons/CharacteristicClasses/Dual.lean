import Arche.Lessons.CharacteristicClasses.Relative

/-! A cocycle with an invertible value on a cycle, on a space with the homology of a sphere: the
cycle generates the homology and the cocycle generates the cohomology. This is the last part of
Steps 4 and 5 of top.bundles.line-classes.proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Dual
open Function Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains Arche.Lessons.Singular
open Arche.Lessons.CharacteristicClasses.Cochains Arche.Lessons.CharacteristicClasses.Relative
universe u v
variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

lemma into₀ : Into (Hom.id (Sing R X)) (none _) (within R ∅) := fun k x h => by
  rw [(Submodule.mem_bot R).mp h]; exact Submodule.zero_mem _
/-- In positive degrees the reduced cohomology is the cohomology. -/
lemma reduced (m : ℕ) : Bijective (hm (chmap (Hom.id _) (into₀ (R := R) (X := X))) (m+2)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨f,hf,rfl⟩ := Cochains.rep x
    obtain ⟨g,hg⟩ := (cl_zero _).mp hx
    refine (cl_zero hf).mpr ⟨coc ∅ (ev g) fun σ h => (h (corner 0)).elim,cc_ext fun σ => ?_⟩
    have h : ev ((Ch (Sing R X) (none _)).δ (m+1) g) σ = ev f σ :=
      congrArg (fun a : (Ch (Sing R X) (none _)).M (m+2) => ev a σ) hg
    refine (ev_δ _ σ).trans (.trans ?_ h)
    refine .trans ?_ (ev_δ g σ).symm
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ev_coc _ _ _)
  · intro x
    obtain ⟨g,hg,rfl⟩ := Cochains.rep x
    let f : (CC R X ∅).M (m+2) := coc ∅ (ev g) fun σ h => (h (corner 0)).elim
    have hf : (CC R X ∅).δ (m+2) f = 0 := cc_ext fun σ => by
      have h : ev ((Ch (Sing R X) (none _)).δ (m+2) g) σ = 0 :=
        congrArg (fun a : (Ch (Sing R X) (none _)).M (m+2+1) => ev a σ) hg
      refine (ev_δ _ σ).trans (.trans ?_ (h.trans (ev_zero σ).symm))
      refine .trans ?_ (ev_δ g σ).symm
      exact Finset.sum_congr rfl fun i _ => congrArg _ (ev_coc _ _ _)
    refine ⟨cl hf,?_⟩
    have e : (chmap (Hom.id _) (into₀ (R := R) (X := X))).f (m+2) f = g :=
      cc_ext fun σ => (ev_id _ f σ).trans (ev_coc _ _ σ)
    rw [hm_cl]
    exact cl_congr _ _ e

theorem generator {m : ℕ} (e : HRed R X (m+2) ≃ₗ[R] R) (o : ∀ k, k ≠ m+2 → Subsingleton (HRed R X k))
    {z : (Sing R X).M (m+2)} (hz : z ∈ Z (all (Sing R X)) (none _) (m+2))
    {f : (CC R X ∅).M (m+2)} (hf : (CC R X ∅).δ (m+2) f = 0) (hu : IsUnit (fn f z)) :
    (∀ y : HRed R X (m+2), ∃ r : R, y = r • cls hz) ∧ (∀ r : R, r • cls hz = 0 → r = 0) ∧
    (∃ E : HC R X ∅ (m+1) ≃ₗ[R] R, ∀ (g : (CC R X ∅).M (m+2)) (hg : (CC R X ∅).δ (m+2) g = 0),
      E (cl hg) = fn g z) ∧ ∀ x : HC R X ∅ (m+1), ∃ r : R, x = r • cl hf := by
  obtain ⟨g,hg,he⟩ := rep (e.symm 1)
  have hr (r : R) : e (r • cls hg) = r := by rw [map_smul,← he,e.apply_symm_apply,smul_eq_mul,mul_one]
  have gen (y : HRed R X (m+2)) : y = e y • cls hg := e.injective (hr _).symm
  set k := e (cls hz) with hk
  have hzg : cls hz = k • cls hg := gen _
  have hb : z - k • g ∈ B (all (Sing R X)) (none _) (m+2) :=
    (cls_eq hz ((Z _ _ _).smul_mem k hg)).mp hzg
  obtain ⟨x,-,q,hq,hx⟩ := mem_B.mp hb
  rw [(Submodule.mem_bot R).mp hq,add_zero] at hx
  have h₁ : fn f (z - k • g) = 0 := by
    rw [← hx]
    exact congrArg (fun a => fn a x) hf
  have h₂ : fn f z = k * fn f g := by
    have := (map_sub (fn f) z (k • g)).symm.trans h₁
    rw [map_smul,smul_eq_mul,sub_eq_zero] at this
    exact this
  have ku : IsUnit k := isUnit_of_mul_isUnit_left (h₂ ▸ hu)
  obtain ⟨u,hu'⟩ := ku
  have G (y : HRed R X (m+2)) : ∃ r : R, y = r • cls hz := ⟨e y * ↑u⁻¹,by
    rw [hzg,smul_smul,← hu',mul_assoc,Units.inv_mul,mul_one]; exact gen y⟩
  have Fr (r : R) (h : r • cls hz = 0) : r = 0 := by
    have : e (r • cls hz) = r * k := by rw [map_smul,smul_eq_mul]
    rw [h,map_zero,← hu'] at this
    exact (Units.mul_left_eq_zero u).mp this.symm
  obtain ⟨⟨E,hE⟩,-⟩ := one_rel (none (Sing R X)) (fun k => by
    have : Module.Projective R ((Sing R X).M k) := inferInstanceAs (Module.Projective R (C(Δ k,X) →₀ R))
    exact Module.Projective.of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm) (m+2) hz G Fr o
  let E' := (LinearEquiv.ofBijective _ (reduced (R := R) (X := X) m)).trans E
  have hE' (g : (CC R X ∅).M (m+2)) (hg : (CC R X ∅).δ (m+2) g = 0) : E' (cl hg) = fn g z :=
    (hE _ _)
  refine ⟨G,Fr,⟨E',hE'⟩,fun x => ?_⟩
  obtain ⟨w,hw⟩ := hu
  refine ⟨E' x * ↑w⁻¹,E'.injective ?_⟩
  rw [map_smul,hE',← hw,smul_eq_mul,mul_assoc,Units.inv_mul,mul_one]
end Arche.Lessons.CharacteristicClasses.Dual
