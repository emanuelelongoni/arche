import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1.Degree

open Arche.Lessons.Singular
open Chains Pairs Arche.Lessons.Singular.Small
open Arche.Lessons.Astra.ClaimsHomology1.Shared
open Function
noncomputable section

private abbrev O := ↥({0}ᶜ : Set Space3)
variable {R : Type} [CommRing R]

/-- Fix one orientation for the punctured space and use its translates everywhere. -/
private def orient (R : Type) [CommRing R] : HRed R O 3 ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (Homotopy.partB_red (R := R) (Excision.radial 3) 3)).trans
    (Excision.sphere (R := R) 3).1.some

private abbrev cycles (R : Type) [CommRing R] (k : ℕ) :=
  Z (Pairs.all (Sing R O)) (Pairs.none _) k

private lemma exactLow {k : ℕ} (hk : k < 3) (z : Chain R O k) (hz : z ∈ cycles R k) :
    z ∈ LinearMap.range (bd R O k) := by
  have hi : Subsingleton (HRed R (Excision.Sph 3) k) :=
    (Excision.sphere 3).2 k hk.ne
  have ho : Subsingleton (HRed R O k) :=
    (Homotopy.partB_red (R := R) (Excision.radial 3) k).1.subsingleton
  have h : cls hz = 0 := Subsingleton.elim _ _
  obtain ⟨a, _, q, hq, ha⟩ := mem_B.mp ((cls_zero _).mp h)
  rw [mem_none.mp hq, add_zero] at ha
  exact ⟨a,ha⟩

/-- At each low degree, lift a projection to cycles through the boundary map.
Only freeness of the chain modules is used, even over integral coefficients. -/
private lemma liftLow (k : ℕ) (hk : k < 3) (P : Chain R O k →ₗ[R] Chain R O k)
    (hp : ∀ c, P c ∈ cycles R k) :
    ∃ L : Chain R O k →ₗ[R] Chain R O (k+1), ∀ c, bd R O k (L c) = P c := by
  let d := bd R O k
  let f := P.codRestrict (LinearMap.range d) (fun c => exactLow hk _ (hp c))
  obtain ⟨L,hL⟩ := Module.projective_lifting_property d.rangeRestrict f (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  exact ⟨L, fun c => congrArg Subtype.val (DFunLike.congr_fun hL c)⟩

private lemma projection (R : Type) [CommRing R] (k : ℕ) (hk : k ≤ 3) :
    ∃ P : Chain R O k →ₗ[R] Chain R O k, (∀ c, P c ∈ cycles R k) ∧
      ∀ c ∈ cycles R k, P c = c := by
  induction k with
  | zero => exact ⟨LinearMap.id, fun _ => trivial, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨P, hp, fix⟩ := ih (by omega)
    obtain ⟨L,hl⟩ := liftLow k hk P hp
    have hc (c : Chain R O (k+1)) : bd R O k c ∈ cycles R k := by
      cases k with
      | zero => trivial
      | succ k => exact ⟨trivial, mem_none.mpr (bdd k c)⟩
    refine ⟨LinearMap.id - L.comp (bd R O k), ?_, ?_⟩
    · intro c
      refine ⟨trivial, mem_none.mpr ?_⟩
      change bd R O k (c - L (bd R O k c)) = 0
      rw [map_sub, hl, fix _ (hc c), sub_self]
    · intro c hc
      change Chain R O (k+1) at c
      have h : bd R O k c = 0 := mem_none.mp hc.2
      change c - L (bd R O k c) = c
      rw [h, map_zero, sub_zero]

private def number (R : Type) [CommRing R] : Chain R O 3 →ₗ[R] R :=
  let h := projection R 3 le_rfl
  (orient R).toLinearMap.comp (Submodule.mkQ _ |>.comp
    (h.choose.codRestrict (cycles R 3) h.choose_spec.1))

private lemma number_eq {c : Chain R O 3} (hc : c ∈ cycles R 3) :
    number R c = orient R (cls hc) := by
  let h := projection R 3 le_rfl
  have e : (h.choose.codRestrict (cycles R 3) h.choose_spec.1) c =
      (⟨c,hc⟩ : cycles R 3) := Subtype.ext (h.choose_spec.2 c hc)
  unfold number
  simp only [LinearMap.comp_apply, e]
  rfl

private lemma number_zero {c : Chain R O 3} (hc : bd R O 2 c = 0) :
    number R c = 0 ↔ ∃ a : Chain R O 4, bd R O 3 a = c := by
  have hz : c ∈ cycles R 3 := ⟨trivial, mem_none.mpr hc⟩
  rw [number_eq hz, map_eq_zero_iff _ (orient R).injective]
  refine (cls_zero hz).trans (mem_B.trans ?_)
  constructor
  · rintro ⟨a,_,q,hq,ha⟩
    rw [mem_none.mp hq, add_zero] at ha
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,trivial,0,mem_none.mpr rfl,by rw [add_zero]; exact ha⟩

private def place (p : Space3) : C(O,Space3) := ⟨fun x => x.val + p, by fun_prop⟩

private lemma place_inj (p : Space3) (k : ℕ) :
    Injective (fun σ : C(Δ k,O) => (place p).comp σ) := by
  intro σ τ eq
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (add_right_cancel
    (show (σ t).val + p = (τ t).val + p from congrArg (fun g : C(Δ k,Space3) => g t) eq))

private lemma inj (p : Space3) (k : ℕ) : Injective (psh R (place p) k) :=
  Finsupp.mapDomain_injective (place_inj p k)

private lemma inside (p : Space3) (k : ℕ) (c : Chain R O k) :
    psh R (place p) k c ∈ region R {p}ᶜ k := by
  refine supported_into (T := Set.univ) (f := psh R (place p) k) (fun σ _ => ?_) c
    (by rw [Finsupp.supported_univ]; trivial)
  rw [psh_single]
  refine Finsupp.single_mem_supported R _ fun t h => (σ t).property ?_
  exact add_right_cancel ((show (σ t).val + p = p from h).trans (zero_add p).symm)

private lemma onto (p : Space3) {k : ℕ} {z : Chain R Space3 k}
    (hz : z ∈ region R {p}ᶜ k) : ∃ c : Chain R O k, psh R (place p) k c = z := by
  change z ∈ LinearMap.range (psh R (place p) k)
  refine supported_into (f := LinearMap.id) (S := LinearMap.range (psh R (place p) k))
    (fun σ hσ => ?_) z hz
  let τ : C(Δ k,O) := ⟨fun t => ⟨σ t - p, sub_ne_zero.mpr (hσ t)⟩, by fun_prop⟩
  refine ⟨Finsupp.single τ 1, ?_⟩
  rw [psh_single, show (place p).comp τ = σ from ContinuousMap.ext fun t => sub_add_cancel _ _]
  rfl

private instance (k : ℕ) : Nonempty C(Δ k,O) :=
  ⟨ContinuousMap.const _ ⟨Excision.north 2, norm_ne_zero_iff.mp
    (by rw [Excision.norm_north]; exact one_ne_zero)⟩⟩

/-- Only the restriction to cycles supported away from p has significance.
Off the supported simplices use an arbitrary extension of the inverse translation. -/
def deg (p : Space3) : Chain R Space3 3 →ₗ[R] R :=
  (number R).comp (Finsupp.lmapDomain R R
    (invFun (fun σ : C(Δ 3,O) => (place p).comp σ)))

private lemma placed (p : Space3) (c : Chain R O 3) :
    deg p (psh R (place p) 3 c) = number R c := by
  refine hom_ext (f := (deg p).comp (psh R (place p) 3)) (g := number R) (fun σ => ?_) c
  simp only [LinearMap.comp_apply, psh_single, deg, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rw [leftInverse_invFun (place_inj p 3) σ]

theorem deg_zero (p : Space3) {z : Chain R Space3 3} (hz : z ∈ region R {p}ᶜ 3)
    (hc : bd R Space3 2 z = 0) : deg p z = 0 ↔ Fills {p}ᶜ z := by
  obtain ⟨c,rfl⟩ := onto p hz
  have hd : bd R O 2 c = 0 := by
    apply inj p 2
    rw [← psh_bd, hc, map_zero]
  rw [placed, number_zero hd]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_,inside p _ a, by rw [psh_bd, ha]⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨u,rfl⟩ := onto p ha
    rw [psh_bd] at e
    exact ⟨u, inj p 3 e⟩

theorem unitCycle (p : Space3) :
    ∃ z ∈ region R {p}ᶜ 3, bd R Space3 2 z = 0 ∧ deg p z = 1 := by
  obtain ⟨c,hc,e⟩ := rep ((orient R).symm 1)
  change Chain R O 3 at c
  have h : bd R O 2 c = 0 := mem_none.mp hc.2
  refine ⟨_,inside p 3 c, by rw [psh_bd, h, map_zero], ?_⟩
  rw [placed, number_eq hc, ← e, LinearEquiv.apply_symm_apply]

/-- Translate by the moving point, always avoiding the origin. -/
theorem along (f : C(unitInterval, Space3)) {z : Chain R Space3 3}
    (hz : z ∈ region R (Set.range f)ᶜ 3) (hc : bd R Space3 2 z = 0) :
    deg (f 0) z = deg (f 1) z := by
  let U := (Set.range f)ᶜ
  let i := Chains.val U
  obtain ⟨c, _, he⟩ := val_onto 3 z hz
  change Chain R U 3 at c
  change psh R i 3 c = z at he
  have hd : bd R U 2 c = 0 := by
    have hi : Injective (psh R i 2) := val_inj _ _
    apply hi
    rw [← psh_bd, he, hc, map_zero]
  let g (t : unitInterval) : C(U,O) :=
    ⟨fun x => ⟨x.val - f t, sub_ne_zero.mpr (fun h => x.property ⟨t,h.symm⟩)⟩, by fun_prop⟩
  let H : (g 0).Homotopy (g 1) := {
    toFun := fun u => g u.1 u.2
    continuous_toFun := by unfold g; simp only [ContinuousMap.coe_mk]; fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  have eq (t : unitInterval) : deg (f t) z = number R (psh R (g t) 3 c) := by
    have comp : psh R (place (f t)) 3 (psh R (g t) 3 c) =
        psh R ((place (f t)).comp (g t)) 3 c := push_comp _ _ _ _
    have idg : (place (f t)).comp (g t) = i := ContinuousMap.ext fun _ => sub_add_cancel _ _
    rw [← placed (f t), comp, idg, he]
  rw [eq, eq]
  symm
  rw [← sub_eq_zero, ← map_sub]
  have zero : bd R O 2 (psh R (g 1) 3 c - psh R (g 0) 3 c) = 0 := by
    rw [map_sub, psh_bd, psh_bd, hd, map_zero, map_zero, sub_zero]
  apply (number_zero zero).mpr
  have prism := Homotopy.P_bd H c
  rw [hd, map_zero, add_zero] at prism
  exact ⟨_, prism⟩

end
end Arche.Lessons.Astra.ClaimsHomology1.Degree
