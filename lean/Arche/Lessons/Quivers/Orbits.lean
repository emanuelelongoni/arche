import Arche.Lessons.Quivers.Shared2
import Arche.Lessons.Quivers.KrullSchmidt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Representations with a given dimension vector over a finite field are families of matrices, and
their classes are the orbits of a finite group. The two estimates of the number of classes that are
used in `ring.quivers.tits-form.proof`: the first bound by the multiplicities of the indecomposable
summands, and the many automorphisms of a representation with a repeated summand. -/

namespace Arche.Lessons.Quivers.Orbits

open Finset Rep MulAction

universe u
variable (K : Type u) [Field K] {I A : Type} (Q : Quiv I A) (d : I → ℕ)

/-- The families of matrices, written as linear maps between the spaces `K ^ dᵢ`. -/
abbrev Mats : Type u := ∀ a, (Fin (d (Q.src a)) → K) →ₗ[K] (Fin (d (Q.tgt a)) → K)

/-- The group `G_d = ∏ GL(dᵢ)`. -/
abbrev Gd : Type u := ∀ i, (Fin (d i) → K) ≃ₗ[K] (Fin (d i) → K)

variable {K Q d}

instance [Finite K] [Finite I] : Finite (Gd K d) :=
  have (i : I) : Finite ((Fin (d i) → K) ≃ₗ[K] (Fin (d i) → K)) := Finite.of_injective (fun e => (e : _ → _)) DFunLike.coe_injective
  inferInstance

/-- The representation of a family of matrices. -/
@[reducible] def ofMats (M : Mats K Q d) : Rep K Q where
  obj i := Fin (d i) → K
  map := M

/-- The group changes the bases. -/
instance : MulAction (Gd K d) (Mats K Q d) where
  smul g M a := (g (Q.tgt a)).toLinearMap ∘ₗ M a ∘ₗ (g (Q.src a)).symm.toLinearMap
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_apply (g : Gd K d) (M : Mats K Q d) (a : A) (x : Fin (d (Q.src a)) → K) :
    (g • M) a x = g (Q.tgt a) (M a ((g (Q.src a)).symm x)) := rfl

lemma smul_eq_iff (g : Gd K d) (M M' : Mats K Q d) :
    g • M = M' ↔ IsHom (ofMats M) (ofMats M') fun i => (g i).toLinearMap := by
  constructor
  · rintro rfl a x
    change (g • M) a (g _ x) = _
    rw [smul_apply, LinearEquiv.symm_apply_apply]; rfl
  · intro h
    refine funext fun a => LinearMap.ext fun x => ?_
    have := h a ((g _).symm x)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this
    rw [smul_apply, ← this]

/-- The orbits are the classes. -/
lemma mem_orbit_iff_iso (M M' : Mats K Q d) :
    M' ∈ orbit (Gd K d) M ↔ (ofMats M).Iso (ofMats M') :=
  exists_congr fun g => smul_eq_iff g M M'

/-- Every representation with the dimension vector `d` belongs to a family of matrices. -/
lemma exists_mats (V : Rep K Q) (h : ∀ i, Module.finrank K (V.obj i) = d i) :
    ∃ M : Mats K Q d, V.Iso (ofMats M) := by
  let e i : V.obj i ≃ₗ[K] (Fin (d i) → K) := (Module.finBasisOfFinrankEq K _ (h i)).equivFun
  refine ⟨fun a => (e _).toLinearMap ∘ₗ V.map a ∘ₗ (e _).symm.toLinearMap, e, fun a x => ?_⟩
  simp

variable [Fintype I]

/-- The total dimension. -/
noncomputable def total (V : Rep K Q) : ℕ := ∑ i, Module.finrank K (V.obj i)

lemma total_iso {V W : Rep K Q} (h : V.Iso W) : total V = total W := by
  obtain ⟨e, -⟩ := h
  exact sum_congr rfl fun i _ => (e i).finrank_eq

lemma total_dsum {ι : Type} [Fintype ι] (F : ι → Rep K Q) : total (dsum F) = ∑ k, total (F k) := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Module.finrank_pi_fintype K

lemma total_pos {V : Rep K Q} (h : ¬ V.IsZero) : 0 < total V := by
  by_contra h0
  refine h fun i => (Module.finrank_zero_iff (R := K)).1 ?_
  have := single_le_sum (f := fun i => Module.finrank K (V.obj i))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold total at h0
  omega

lemma total_ofMats (M : Mats K Q d) : total (ofMats M) = ∑ i, d i :=
  sum_congr rfl fun i _ => by simp

variable {N : ℕ} {W : Fin N → Rep K Q}

/-- A decomposition in which every summand is on the list `W`. -/
lemma exists_kinds (hW : ∀ V : Rep K Q, V.Indec → ∃ k, V.Iso (W k)) (V : Rep K Q) :
    ∃ (r : ℕ) (σ : Fin r → Fin N), (∀ k, (W (σ k)).Indec) ∧ V.Iso (dsum fun k => W (σ k)) := by
  obtain ⟨r, F, hF, h⟩ := KrullSchmidt.exists_decomposition V
  choose σ hσ using fun k => hW _ (hF k)
  exact ⟨r, σ, fun k => (hF k).iso (hσ k), h.trans (dsum_congr hσ)⟩

/-- `ring.quivers.tits-form.proof`, step 2: with `N` classes of indecomposable representations
there are at most `(|d| + 1) ^ N` classes with the dimension vector `d`. -/
theorem few_classes (hW : ∀ V : Rep K Q, V.Indec → ∃ k, V.Iso (W k)) :
    Nat.card (orbitRel.Quotient (Gd K d) (Mats K Q d)) ≤ (∑ i, d i + 1) ^ N := by
  classical
  choose r σ hσ h using fun M : Mats K Q d => exists_kinds hW (ofMats M)
  -- the number of the summands of each kind
  have hr (M : Mats K Q d) : r M ≤ ∑ i, d i := by
    rw [← total_ofMats M, total_iso (h M), total_dsum]
    simpa using sum_le_sum (f := fun _ => 1) fun k (_ : k ∈ univ) =>
      Nat.succ_le_of_lt (total_pos (hσ M k).1)
  let mult (M : Mats K Q d) (j : Fin N) : Fin (∑ i, d i + 1) :=
    ⟨Fintype.card {k // σ M k = j}, by
      have := Fintype.card_subtype_le fun k => σ M k = j
      have := hr M
      rw [Fintype.card_fin] at *
      omega⟩
  -- they determine the class
  have key (M M' : Mats K Q d) (e : mult M = mult M') : (ofMats M').Iso (ofMats M) := by
    have hc (j : Fin N) : Fintype.card {k // σ M' k = j} = Fintype.card {k // σ M k = j} :=
      (congrArg Fin.val (congrFun e j)).symm
    let E := Equiv.ofFiberEquiv fun j => Fintype.equivOfCardEq (hc j)
    have hE k : σ M (E k) = σ M' k := Equiv.ofFiberEquiv_map _ k
    have h1 := dsum_reindex E fun k => W (σ M k)
    simp only [hE] at h1
    exact (h M').trans (h1.symm.trans (h M).symm)
  let out : orbitRel.Quotient (Gd K d) (Mats K Q d) → Mats K Q d := Quotient.out
  have inj : Function.Injective fun c => mult (out c) := by
    intro c c' e
    have := (mem_orbit_iff_iso _ _).2 (key _ _ e)
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound this
  have := Nat.card_le_card_of_injective _ inj
  simpa using this

/-! ### Automorphisms -/

omit [Fintype I] in
/-- If a kind occurs at least `s` times, the sum of `s` copies is a direct summand. -/
lemma exists_power {V : Rep K Q} {r s : ℕ} {σ : Fin r → Fin N} {j : Fin N}
    (h : V.Iso (dsum fun k => W (σ k))) (hs : s ≤ (univ.filter fun k => σ k = j).card) :
    ∃ X : Rep K Q, V.Iso ((dsum fun _ : Fin s => W j).prod X) := by
  classical
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hs
  let e : Fin s ≃ {k // k ∈ T} := Fintype.equivOfCardEq (by simp [hc])
  have h1 := h.trans (dsum_reindex (Equiv.sumCompl (· ∈ T)) _)
  have h2 := dsum_sum (fun k : {k // k ∈ T} => W (σ k)) (fun k : {k // k ∉ T} => W (σ k))
  have h3 : (fun k => W (σ (Equiv.sumCompl (· ∈ T) k))) =
      Sum.elim (fun k : {k // k ∈ T} => W (σ k)) (fun k : {k // k ∉ T} => W (σ k)) := by
    funext k; cases k <;> rfl
  rw [h3] at h1
  refine ⟨_, h1.trans (h2.symm.trans (Iso.prod ((dsum_reindex e _).trans ?_) (Iso.refl _)))⟩
  refine dsum_congr fun k => ?_
  rw [(mem_filter.1 (hT (e k).2)).2]
  exact Iso.refl _

section Act
variable {E : Type u} [AddCommGroup E] [Module K E] {s : ℕ}

/-- A matrix acts on `E ^ s`. -/
def act (g : Matrix (Fin s) (Fin s) K) : (Fin s → E) →ₗ[K] (Fin s → E) :=
  LinearMap.pi fun k => ∑ l, g k l • LinearMap.proj l

lemma act_apply (g : Matrix (Fin s) (Fin s) K) (x : Fin s → E) (k : Fin s) :
    act g x k = ∑ l, g k l • x l := by simp [act]

lemma act_mul (g h : Matrix (Fin s) (Fin s) K) :
    act (g * h) = (act g ∘ₗ act h : (Fin s → E) →ₗ[K] _) := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp only [LinearMap.comp_apply, act_apply, Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
  exact sum_comm

lemma act_one : act (1 : Matrix (Fin s) (Fin s) K) = (LinearMap.id : (Fin s → E) →ₗ[K] _) := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply, Matrix.one_apply]

/-- An invertible matrix acts by a bijection. -/
def actEquiv (g : GL (Fin s) K) : (Fin s → E) ≃ₗ[K] (Fin s → E) :=
  LinearEquiv.ofLinearMap (act g.val) (act g⁻¹.val)
    (by rw [← act_mul, Units.mul_inv, act_one]) (by rw [← act_mul, Units.inv_mul, act_one])

lemma act_inj [Nontrivial E] {g h : Matrix (Fin s) (Fin s) K}
    (e : (act g : (Fin s → E) →ₗ[K] _) = act h) : g = h := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  ext k l
  have := congrFun (LinearMap.congr_fun e (Pi.single l v)) k
  simp only [act_apply] at this
  rw [sum_eq_single l (fun b _ hb => by simp [hb]) (by simp),
    sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)] at this
  simp only [Pi.single_eq_same] at this
  exact smul_left_injective K hv this

end Act

omit [Fintype I] in
/-- `GL s` acts on `U ^ s` by automorphisms, so a representation with this summand has at least
`|GL s|` automorphisms. They are the elements of the group that fix the matrices. -/
lemma card_GL_le [Finite I] [Finite K] {M : Mats K Q d} {U X : Rep K Q} (hU : ¬ U.IsZero) {s : ℕ}
    (h : (ofMats M).Iso ((dsum fun _ : Fin s => U).prod X)) :
    Nat.card (GL (Fin s) K) ≤ Nat.card (stabilizer (Gd K d) M) := by
  obtain ⟨e, he⟩ := h
  let f (g : GL (Fin s) K) (i : I) : (Fin (d i) → K) ≃ₗ[K] (Fin (d i) → K) :=
    (e i).trans (((actEquiv g).prodCongr (LinearEquiv.refl K (X.obj i))).trans (e i).symm)
  have hf g i x : f g i x = (e i).symm (act g.val (e i x).1, (e i x).2) := rfl
  have hfix g : f g • M = M := by
    rw [smul_eq_iff]
    intro a x
    change M a (f g _ x) = f g _ (M a x)
    have h1 : ∀ x, ((dsum fun _ : Fin s => U).prod X).map a (e _ x) = e _ (M a x) := he a
    apply (e _).injective
    rw [← h1, hf, hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← h1]
    refine Prod.ext (funext fun k => ?_) rfl
    change U.map a (act _ _ k) = act _ _ k
    rw [act_apply, act_apply, map_sum]
    exact sum_congr rfl fun l _ => map_smul _ _ _
  refine Nat.card_le_card_of_injective (fun g => ⟨f g, hfix g⟩) fun g g' hg => ?_
  have hg' : f g = f g' := congrArg Subtype.val hg
  unfold IsZero at hU
  push Not at hU
  obtain ⟨i, hi⟩ := hU
  have : Nontrivial (U.obj i) := hi
  refine Units.ext (act_inj (E := U.obj i) (LinearMap.ext fun x => ?_))
  have h2 := LinearEquiv.congr_fun (congrFun hg' i) ((e i).symm (x, 0))
  rw [hf, hf, LinearEquiv.apply_symm_apply] at h2
  exact congrArg Prod.fst ((e i).symm.injective h2)

end Arche.Lessons.Quivers.Orbits
