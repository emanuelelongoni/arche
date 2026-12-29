import Mathlib
import Arche.Lessons.Astra.LinearPslSimple1.Normal
import Arche.Lessons.Astra.LinearPslSimple1.Small
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Astra.LinearPslSimple1.Derived
import Arche.Lessons.Astra.LinearProjectiveSpace1.Clear
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines

/-! Certificates for the worked solutions of exercises on the simplicity of `PSL_n`. -/

namespace Arche.Lessons.Sol.L4.B36

open Matrix Matrix.SpecialLinearGroup Subgroup
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement
open Arche.Lessons.Astra.LinearPslSimple1

/-! ### Exercise 2 -/

/-- Normal subgroups: their number and the set of their orders. -/
def Census (G : Type*) [Group G] (k : ℕ) (s : Finset ℕ) : Prop :=
  Nat.card {N : Subgroup G // N.Normal} = k ∧
  Set.range (fun N : {N : Subgroup G // N.Normal} => Nat.card N.1) = ↑s

lemma census {G : Type*} [Group G] [Finite G] {k : ℕ} {s : Finset ℕ}
    (h : Nat.card {N : Subgroup G // N.Normal} = k) (hs : s.card = k)
    (h' : ∀ m ∈ s, ∃ N : Subgroup G, N.Normal ∧ Nat.card N = m) : Census G k s := by
  classical
  refine ⟨h, ?_⟩
  have := Fintype.ofFinite {N : Subgroup G // N.Normal}
  let f := fun N : {N : Subgroup G // N.Normal} => Nat.card N.1
  have sub : s ⊆ Finset.univ.image f := by
    intro m hm
    obtain ⟨N, hN, hc⟩ := h' m hm
    exact Finset.mem_image.mpr ⟨⟨N, hN⟩, Finset.mem_univ _, hc⟩
  have le : (Finset.univ.image f).card ≤ s.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h, hs]
  have e := Finset.eq_of_subset_of_card_le sub le
  show Set.range f = ↑s
  rw [e, Finset.coe_image, Finset.coe_univ, Set.image_univ]

section General
variable (F : Type*) [Field F] [Finite F] (n : ℕ)

/-- Over a finite field: subgroups of the centre and the determinant preimages. -/
lemma glMembers (hn : 2 ≤ n) (d : ℕ) (hd : d ∣ Nat.card F - 1) :
    (∃ N : Subgroup (GL (Fin n) F), N.Normal ∧ N ≤ center (GL (Fin n) F) ∧ Nat.card N = d) ∧
    (∃ N : Subgroup (GL (Fin n) F), N.Normal ∧
        Nat.card N = Nat.card SL(n,F) * d) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : Subgroup Fˣ, Nat.card D = d := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have ho : orderOf g = Nat.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
    refine ⟨zpowers (g ^ (orderOf g / d)), ?_⟩
    rw [Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' (ho ▸ hd)
  constructor
  · let f : Fˣ →* GL (Fin n) F := Matrix.GeneralLinearGroup.scalar (Fin n)
    have inj : Function.Injective f := by
      intro a b h
      have := congrArg (fun g : GL (Fin n) F => g.val 0 0) h
      exact Units.ext (by simpa [f] using this)
    have cen : D.map f ≤ center (GL (Fin n) F) := by
      rintro _ ⟨a, _, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g
      apply Units.ext
      change g.val * Matrix.scalar (Fin n) (a : F) = Matrix.scalar (Fin n) (a : F) * g.val
      exact (Matrix.scalar_commute (a : F) (fun _ => Commute.all _ _) g.val).eq.symm
    refine ⟨D.map f, ⟨fun x hx g => ?_⟩, cen, ?_⟩
    · have := Subgroup.mem_center_iff.mp (cen hx) g
      rw [this, mul_inv_cancel_right]
      exact hx
    · rw [card_map_of_injective inj, hD]
  · let δ : GL (Fin n) F →* Fˣ := GeneralLinearGroup.det
    have sur : Function.Surjective δ := by
      intro a
      have h : (diagonal (Pi.mulSingle (0 : Fin n) (a : F))).det = a := by
        rw [det_diagonal]
        simp [Finset.prod_pi_mulSingle']
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (by rw [h]; exact a.ne_zero), Units.ext ?_⟩
      exact h
    refine ⟨D.comap δ, inferInstance, ?_⟩
    have hk : Nat.card δ.ker = Nat.card SL(n,F) := by
      let k : SL(n,F) →* δ.ker := (toGL : SL(n,F) →* GL (Fin n) F).codRestrict δ.ker (fun A => by
        apply Units.ext
        exact A.2)
      have bij : Function.Bijective k := by
        constructor
        · intro a b h
          exact toGL_injective (congrArg Subtype.val h)
        · rintro ⟨g, hg⟩
          have h1 : g.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
          exact ⟨⟨g.val, h1⟩, Subtype.ext (Units.ext rfl)⟩
      exact (Nat.card_congr (MulEquiv.ofBijective k bij).toEquiv).symm
    let r : D.comap δ →* D := δ.subgroupComap D
    have rs : Function.Surjective r := δ.subgroupComap_surjective D sur
    have hr : Nat.card r.ker = Nat.card δ.ker := by
      have e : r.ker = δ.ker.subgroupOf (D.comap δ) := by
        ext x
        rw [MonoidHom.mem_ker, mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
        rfl
      rw [e]
      exact Nat.card_congr (subgroupOfEquivOfLe (fun x hx => by
        rw [mem_comap, MonoidHom.mem_ker.mp hx]; exact D.one_mem)).toEquiv
    rw [← card_ker_mul_card_of_surjective rs, hr, hk, hD]

lemma slCard [Fintype F] (hn : 2 ≤ n) :
    Nat.card SL(n,F) * (Fintype.card F - 1) =
      ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, N, _, hN⟩ := glMembers F n hn (Nat.card F - 1) dvd_rfl
  have h := Matrix.card_SL_field (𝔽 := F) n
  rw [h, Nat.div_mul_cancel]
  have hg := Matrix.card_GL_field (𝔽 := F) n
  rw [← hg]
  have hd : (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker.index = Fintype.card F - 1 := by
    have sur : Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) := by
      intro a
      have h : (diagonal (Pi.mulSingle (0 : Fin n) (a : F))).det = a := by
        rw [det_diagonal]
        simp [Finset.prod_pi_mulSingle']
      exact ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal (Pi.mulSingle (0 : Fin n) (a : F)))
        (by rw [h]; exact a.ne_zero), Units.ext h⟩
    rw [index_ker, MonoidHom.range_eq_top.mpr sur, card_top, Nat.card_units,
      Nat.card_eq_fintype_card]
  rw [← hd]
  exact index_dvd_card _

end General

lemma centerCard (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (center SL(n,F)) = n.gcd (Nat.card F - 1) := by
  have : NeZero n := ⟨by omega⟩
  have e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)
  rw [Nat.card_congr e.toEquiv]
  have hm : max (Fintype.card (Fin n)) 1 = n := by rw [Fintype.card_fin]; omega
  rw [hm]
  change Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]

lemma slCensus (F : Type) [Field F] [Finite F] (hF : Nat.card F = 9) :
    Census SL(2,F) 3 {1, 2, 720} ∧ Nat.card (center SL(2,F)) = 2 ∧ Nat.card SL(2,F) = 720 := by
  have := Fintype.ofFinite F
  have hF' : Fintype.card F = 9 := by rwa [← Nat.card_eq_fintype_card]
  have hf : Shared.Good 2 F := fun _ => by omega
  have hc : Nat.card (center SL(2,F)) = 2 := by
    rw [centerCard F 2 le_rfl, hF]; decide
  have hs : Nat.card SL(2,F) = 720 := by
    have := slCard F 2 le_rfl
    rw [hF'] at this
    simp [Fin.prod_univ_two] at this
    omega
  have h := ((Normal.classification le_rfl hf).2.2.2.2.2.2.2.2.2 inferInstance).1
  rw [hF] at h
  refine ⟨census (k := 3) (h.trans (by decide)) (by decide) ?_, hc, hs⟩
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨⊥, inferInstance, card_bot⟩
  · exact ⟨center _, inferInstance, hc⟩
  · exact ⟨⊤, inferInstance, by rw [card_top, hs]⟩

/-- x.grp.linear.psl-simple.02.solution -/
theorem ex02 :
    (∀ (F : Type) [Field F], Nat.card F = 9 →
      Census SL(2,F) 3 {1, 2, 720} ∧ Nat.card (center SL(2,F)) = 2) ∧
    (∀ (F : Type) [Field F], Nat.card F = 4 →
      Census (GL (Fin 2) F) 4 {1, 3, 60, 180}) ∧
    (∀ (F : Type) [Field F], Nat.card F = 2 →
      Census (GL (Fin 3) F) 2 {1, 168} ∧ IsSimpleGroup (GL (Fin 3) F)) ∧
    (∀ (F : Type) [Field F], Nat.card F = 9 →
      Census (GL (Fin 2) F) 8 {1, 2, 4, 8, 720, 1440, 2880, 5760} ∧
      (∀ d ∈ ({1,2,4,8} : Finset ℕ), ∃ N : Subgroup (GL (Fin 2) F),
        N.Normal ∧ N ≤ center (GL (Fin 2) F) ∧ Nat.card N = d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ hF
    have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    exact ⟨(slCensus F hF).1, (slCensus F hF).2.1⟩
  · intro F _ hF
    have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    have := Fintype.ofFinite F
    have hF' : Fintype.card F = 4 := by rwa [← Nat.card_eq_fintype_card]
    have hf : Shared.Good 2 F := fun _ => by omega
    have hs : Nat.card SL(2,F) = 60 := by
      have := slCard F 2 le_rfl
      rw [hF'] at this
      simp [Fin.prod_univ_two] at this
      omega
    have h := ((Normal.classification le_rfl hf).2.2.2.2.2.2.2.2.2 inferInstance).2.1
    rw [hF] at h
    have d1 := glMembers F 2 le_rfl 1 (one_dvd _)
    have d3 := glMembers F 2 le_rfl 3 (by rw [hF])
    rw [hs] at d1 d3
    refine census (k := 4) (h.trans (by decide)) (by decide) ?_
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨N, a, _, c⟩ := d1.1; exact ⟨N, a, c⟩
    · obtain ⟨N, a, _, c⟩ := d3.1; exact ⟨N, a, c⟩
    · exact d1.2
    · exact d3.2
  · intro F _ hF
    have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    have := Fintype.ofFinite F
    have hF' : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hf : Shared.Good 3 F := fun h => by omega
    have hs : Nat.card SL(3,F) = 168 := by
      have := slCard F 3 (by omega)
      rw [hF'] at this
      simp [Fin.prod_univ_three] at this
      omega
    have c := Normal.classification (n := 3) (F := F) (by omega) hf
    have h := (c.2.2.2.2.2.2.2.2.2 inferInstance).2.1
    rw [hF] at h
    have d1 := glMembers F 3 (by omega) 1 (one_dvd _)
    rw [hs] at d1
    have cen : Census (GL (Fin 3) F) 2 {1, 168} := by
      refine census (k := 2) (h.trans (by decide)) (by decide) ?_
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · obtain ⟨N, a, _, c⟩ := d1.1; exact ⟨N, a, c⟩
      · exact d1.2
    refine ⟨cen, ?_⟩
    have units : Subsingleton Fˣ := by
      have : Nat.card Fˣ = 1 := by rw [Nat.card_units, hF]
      exact (Nat.card_eq_one_iff_unique.mp this).1
    have nt : Nontrivial (GL (Fin 3) F) := by
      obtain ⟨N, _, hN⟩ := d1.2
      have : 1 < Nat.card (GL (Fin 3) F) := by
        have := Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card N)
        omega
      exact Finite.one_lt_card_iff_nontrivial.mp this
    refine ⟨fun N hN => ?_⟩
    rcases (c.2.1 N).mp hN with hz | hS
    · left
      apply (eq_bot_iff_forall _).mpr
      intro g hg
      have := hz hg
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at this
      obtain ⟨a, rfl⟩ := this
      rw [Subsingleton.elim a 1, map_one]
    · right
      apply top_le_iff.mp
      intro g _
      apply hS
      have h1 : g.val.det = 1 := by
        have := congrArg Units.val (Subsingleton.elim (GeneralLinearGroup.det g) 1)
        exact this
      exact ⟨⟨g.val, h1⟩, Units.ext rfl⟩
  · intro F _ hF
    have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    have := Fintype.ofFinite F
    have hF' : Fintype.card F = 9 := by rwa [← Nat.card_eq_fintype_card]
    have hf : Shared.Good 2 F := fun _ => by omega
    have hs := (slCensus F hF).2.2
    have h := ((Normal.classification le_rfl hf).2.2.2.2.2.2.2.2.2 inferInstance).2.1
    rw [hF] at h
    have mem : ∀ d ∈ ({1,2,4,8} : Finset ℕ), d ∣ Nat.card F - 1 := by
      rw [hF]; decide
    have m := fun d hd => glMembers F 2 le_rfl d (mem d hd)
    have d1 := m 1 (by decide)
    have d2 := m 2 (by decide)
    have d4 := m 4 (by decide)
    have d8 := m 8 (by decide)
    rw [hs] at d1 d2 d4 d8
    refine ⟨census (k := 8) (h.trans (by decide)) (by decide) ?_, fun d hd => (m d hd).1⟩
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨N, a, _, c⟩ := d1.1; exact ⟨N, a, c⟩
    · obtain ⟨N, a, _, c⟩ := d2.1; exact ⟨N, a, c⟩
    · obtain ⟨N, a, _, c⟩ := d4.1; exact ⟨N, a, c⟩
    · obtain ⟨N, a, _, c⟩ := d8.1; exact ⟨N, a, c⟩
    · exact d1.2
    · exact d2.2
    · exact d4.2
    · exact d8.2

/-! ### Exercise 4 -/

section Four
variable {F : Type*} [Field F] {n : ℕ}

/-- `M` moves every vector by a multiple of `w`, through a form vanishing at `w`. -/
def along (w : Fin n → F) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ f : (Fin n → F) →ₗ[F] F, f w = 0 ∧ ∀ v, M *ᵥ v = v + f v • w

/-- `M` is a transvection with direction the line of `w`. -/
def isTransvection (w : Fin n → F) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ f : (Fin n → F) →ₗ[F] F, f ≠ 0 ∧ f w = 0 ∧ ∀ v, M *ᵥ v = v + f v • w

lemma along_iff (w : Fin n → F) (hw : w ≠ 0) (M : Matrix (Fin n) (Fin n) F) :
    along w M ↔ M = 1 ∨ isTransvection w M := by
  constructor
  · rintro ⟨f, hf, h⟩
    by_cases h0 : f = 0
    · left
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [h, h0, one_mulVec]; simp
    · exact Or.inr ⟨f, h0, hf, h⟩
  · rintro (rfl | ⟨f, _, hf, h⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨f, hf, h⟩

lemma carry (g : GL (Fin n) F) (w : Fin n → F) (M) (h : along w M) :
    along (g.val *ᵥ w) (g.val * M * (g⁻¹).val) := by
  obtain ⟨f, hf, h⟩ := h
  have e1 : (g⁻¹).val * g.val = 1 := g.inv_val
  have e2 : g.val * (g⁻¹).val = 1 := g.val_inv
  refine ⟨f.comp (g⁻¹).val.mulVecLin, ?_, fun v => ?_⟩
  · simp [mulVec_mulVec, e1, hf]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_add, mulVec_smul, mulVec_mulVec,
      e2, one_mulVec]
    rfl

lemma scale (w : Fin n → F) (c : Fˣ) (M) (h : along w M) : along ((c : F) • w) M := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨(↑c⁻¹ : F) • f, by simp [hf], fun v => ?_⟩
  rw [h, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  congr 2
  rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

lemma conjugated (g : GL (Fin n) F) (w u : Fin n → F) (c : Fˣ) (h : g.val *ᵥ w = (c : F) • u) :
    (fun M => g.val * M * (g⁻¹).val) '' {M | along w M} = {M | along u M} := by
  have e1 : (g⁻¹).val * g.val = 1 := g.inv_val
  have e2 : g.val * (g⁻¹).val = 1 := g.val_inv
  ext N
  constructor
  · rintro ⟨M, hM, rfl⟩
    have := scale _ c⁻¹ _ (carry g w M hM)
    rwa [h, smul_smul, Units.inv_mul, one_smul] at this
  · intro hN
    refine ⟨(g⁻¹).val * N * g.val, ?_, ?_⟩
    · have := carry g⁻¹ _ _ (scale _ c _ hN)
      rwa [← h, mulVec_mulVec, e1, one_mulVec, inv_inv] at this
    · simp only [Matrix.mul_assoc]
      rw [e2, Matrix.mul_one, ← Matrix.mul_assoc, e2, Matrix.one_mul]

lemma det_along (w : Fin n → F) (M) (h : along w M) : M.det = 1 := by
  obtain ⟨f, hf, h⟩ := h
  have e : M = 1 + replicateCol Unit w * replicateRow Unit (fun i => f (Pi.single i 1)) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [h, add_mulVec, one_mulVec]
    congr 1
    ext j
    simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, mul_comm]
  rw [e, det_one_add_replicateCol_mul_replicateRow]
  have : (fun i => f (Pi.single i 1)) ⬝ᵥ w = f w := by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp [dotProduct, mul_comm]
  rw [this, hf, add_zero]

/-- x.grp.linear.psl-simple.04.solution -/
theorem ex04 (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) (e u : Fin n → F)
    (he : e = Pi.single ⟨0, by omega⟩ 1) (hu : u ≠ 0)
    (τ : SL(n,F)) (hτ : isTransvection u τ.val) :
    (∀ M, along e M → M.det = 1) ∧
    (∃ g : SL(n,F), ∃ c : Fˣ, g.val *ᵥ e = (c : F) • u) ∧
    (∀ g : SL(n,F), ∀ c : Fˣ, g.val *ᵥ e = (c : F) • u →
      (fun M => g.val * M * (g⁻¹).val) '' {M | along e M} = {M | along u M} ∧
      (∀ M, along u M ↔ M = 1 ∨ isTransvection u M) ∧
      τ.val ∈ (fun M => g.val * M * (g⁻¹).val) '' {M | along e M}) ∧
    (∀ g₀ : GL (Fin n) F, ∀ c : Fˣ, g₀.val *ᵥ e = (c : F) • u →
      ∃ d : GL (Fin n) F, d.val = diagonal (Pi.mulSingle ⟨0, by omega⟩ (g₀.val.det)⁻¹) ∧
        (g₀ * d).val.det = 1 ∧
        (fun M => d.val * M * (d⁻¹).val) '' {M | along e M} = {M | along e M} ∧
        (fun M => (g₀ * d).val * M * ((g₀ * d)⁻¹).val) '' {M | along e M} =
          (fun M => g₀.val * M * (g₀⁻¹).val) '' {M | along e M}) := by
  have e0 : e ≠ 0 := by
    intro h
    rw [he] at h
    simpa using congrFun h ⟨0, by omega⟩
  refine ⟨det_along e, ?_, ?_, ?_⟩
  · have two := (Arche.Lessons.Astra.LinearProjectiveSpace1.Clear.stabiliserRoute
      (F := F) (n := n) hn).1.1
    have := MulAction.isPretransitive_of_is_two_pretransitive (G := SL(n,F))
      (α := ℙ F (Fin n → F))
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(n,F)
      (Projectivization.mk F e e0) (Projectivization.mk F u hu)
    have hg' : Projectivization.mk F (g.val *ᵥ e) (by
        intro h
        apply e0
        have := congrArg (fun v => (g⁻¹).val *ᵥ v) h
        simp only [mulVec_mulVec, mulVec_zero, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mulVec] at this
        exact this) =
        Projectivization.mk F u hu := hg
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hg'
    exact ⟨g, c, hc.symm⟩
  · intro g c h
    have hc := conjugated g.toGL e u c h
    have hi : (g.toGL⁻¹).val = (g⁻¹).val := by
      rw [← map_inv]; rfl
    have hv : g.toGL.val = g.val := rfl
    rw [hi, hv] at hc
    refine ⟨hc, along_iff u hu, ?_⟩
    rw [hc]
    exact (along_iff u hu _).mpr (Or.inr hτ)
  · intro g₀ c h
    set i0 : Fin n := ⟨0, by omega⟩ with hi0
    have hdet : g₀.val.det ≠ 0 := g₀.det_ne_zero
    have dd : (diagonal (Pi.mulSingle i0 (g₀.val.det)⁻¹)).det = (g₀.val.det)⁻¹ := by
      rw [det_diagonal]; simp [Finset.prod_pi_mulSingle']
    let d : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero _ (dd ▸ inv_ne_zero hdet)
    have dv : d.val = diagonal (Pi.mulSingle i0 (g₀.val.det)⁻¹) := rfl
    have de : d.val *ᵥ e = ((Units.mk0 _ (inv_ne_zero hdet) : Fˣ) : F) • e := by
      rw [dv, he]
      ext j
      rw [mulVec_diagonal]
      by_cases hj : j = i0
      · subst hj; simp
      · simp [hj]
    have hd := conjugated d e e _ de
    refine ⟨d, dv, ?_, hd, ?_⟩
    · rw [GeneralLinearGroup.coe_mul, det_mul, dv, dd, mul_inv_cancel₀ hdet]
    · have : (fun M => (g₀ * d).val * M * ((g₀ * d)⁻¹).val) =
          (fun N => g₀.val * N * (g₀⁻¹).val) ∘ (fun M => d.val * M * (d⁻¹).val) := by
        funext M
        simp only [Function.comp, _root_.mul_inv_rev, GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [this, Set.image_comp, hd]

end Four

/-! ### Exercise 5 -/

abbrev S3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def E12 (b : ZMod 3) : S3 := ⟨!![1, b; 0, 1], by rw [det_fin_two_of]; ring⟩
def E21 (b : ZMod 3) : S3 := ⟨!![1, 0; b, 1], by rw [det_fin_two_of]; ring⟩

/-- Iwasawa's criterion, the inference of step 5. -/
lemma iwasawa {G α : Type*} [Group G] [MulAction G α] [MulAction.IsPreprimitive G α]
    (I : MulAction.IwasawaStructure G α) [Nontrivial (G ⧸ (MulAction.toPermHom G α).ker)]
    (perfect : commutator G = ⊤) : IsSimpleGroup (G ⧸ (MulAction.toPermHom G α).ker) := by
  refine ⟨fun N hN => ?_⟩
  have sur := QuotientGroup.mk'_surjective (MulAction.toPermHom G α).ker
  have hm := map_comap_eq_self_of_surjective sur N
  by_cases h : MulAction.fixedPoints (N.comap (QuotientGroup.mk' _)) α = Set.univ
  · left
    rw [← hm, eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [MonoidHom.mem_ker]
    ext a
    have : a ∈ MulAction.fixedPoints (N.comap (QuotientGroup.mk' _)) α := h ▸ Set.mem_univ a
    exact this ⟨g, hg⟩
  · right
    have := I.commutator_le _ h
    rw [perfect, top_le_iff] at this
    rw [← hm, this, map_top_of_surjective _ sur]

/-- x.grp.linear.psl-simple.05.solution -/
theorem ex05 :
    -- Step 1
    (MulAction.IsMultiplyPretransitive S3 (ℙ (ZMod 3) (Fin 2 → ZMod 3)) 2 ∧
      MulAction.IsPreprimitive S3 (ℙ (ZMod 3) (Fin 2 → ZMod 3)) ∧
      Nat.card (ℙ (ZMod 3) (Fin 2 → ZMod 3)) = 4 ∧
      (∀ g : S3, (∀ x : ℙ (ZMod 3) (Fin 2 → ZMod 3), g • x = x) ↔ g = 1 ∨ g = -1)) ∧
    -- Step 2
    ((∀ g : S3, g • Projectivization.mk (ZMod 3) (Pi.single 0 1 : Fin 2 → ZMod 3)
          (by simp) = Projectivization.mk (ZMod 3) (Pi.single 0 1) (by simp) ↔ g.val 1 0 = 0) ∧
      (∀ g : S3, g.val 1 0 = 0 → ∀ b, ∃ b', g * E12 b * g⁻¹ = E12 b') ∧
      (∀ a b, E12 a * E12 b = E12 b * E12 a)) ∧
    -- Step 3
    ((∀ b, ∃ g : S3, g * E12 (-b) * g⁻¹ = E21 b) ∧
      Subgroup.closure (Set.range E12 ∪ Set.range E21) = ⊤) ∧
    -- Step 4
    ((∀ (F : Type) [Field F] (a : Fˣ) (b : F) (D T : Matrix.SpecialLinearGroup (Fin 2) F),
        D.val = !![(a : F), 0; 0, (a : F)⁻¹] → T.val = !![1, b; 0, 1] →
        (⁅D, T⁆).val = !![1, ((a : F)^2 - 1) * b; 0, 1]) ∧
      (3 : ZMod 3) = 0 ∧ (∀ b : ZMod 3, E12 (3 * b) = 1) ∧
      (∀ a : (ZMod 3)ˣ, (a : ZMod 3)^2 - 1 = 0) ∧
      commutator S3 ≠ ⊤ ∧ Nat.card (commutator S3) = 8 ∧
      Nonempty (QuaternionGroup 2 ≃* commutator S3)) ∧
    -- Step 5 follows from steps 1 to 4
    (∀ (G α : Type) [Group G] [MulAction G α] [MulAction.IsPreprimitive G α]
      (_ : MulAction.IwasawaStructure G α)
      [Nontrivial (G ⧸ (MulAction.toPermHom G α).ker)],
      commutator G = ⊤ → IsSimpleGroup (G ⧸ (MulAction.toPermHom G α).ker)) ∧
    -- The claim is false
    ((∃ N : Subgroup PSL(2, ZMod 3), N.Normal ∧ Nat.card N = 4) ∧
      ¬ IsSimpleGroup PSL(2, ZMod 3)) := by
  have four := Arche.Lessons.Astra.LinearProjectiveSpace1.Clear.stabiliserRoute
    (F := ZMod 3) (n := 2) le_rfl
  have h3 : Nat.card (ZMod 3) = 3 := by simp
  have th := Derived.three h3
  refine ⟨⟨four.1.1, four.1.2, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, by decide, ?_, by decide, ?_, th.2.2.1, th.2.2.2.2.1⟩,
    fun G α _ _ _ I _ h => iwasawa I h, ?_⟩
  · rw [Projectivization.card_of_finrank_two (ZMod 3) (Fin 2 → ZMod 3) (by simp), h3]
  · intro g
    have k : (∀ x : ℙ (ZMod 3) (Fin 2 → ZMod 3), g • x = x) ↔ g ∈ center S3 := by
      rw [← Projectivization.SL_mulAction_ker, MonoidHom.mem_ker, Equiv.ext_iff]
      rfl
    rw [k, th.2.2.2.2.2.2.2.1]
  · intro g
    have e : g • Projectivization.mk (ZMod 3) (Pi.single 0 1 : Fin 2 → ZMod 3) (by simp) =
        Projectivization.mk (ZMod 3) (g.val *ᵥ Pi.single 0 1) (by
          intro h
          have h' := congrArg (fun v => (g⁻¹).val *ᵥ v) h
          simp only [mulVec_mulVec, mulVec_zero, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, one_mulVec] at h'
          simpa using congrFun h' 0) := rfl
    rw [e, Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a, ha⟩
      have := congrFun ha 1
      simpa [mulVec_single_one] using this.symm
    · intro h
      refine ⟨g.val 0 0, ?_⟩
      ext i
      fin_cases i <;> simp [mulVec_single_one, h]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply top_le_iff.mp
    intro x _
    have : Subgroup.closure (Set.range E12 ∪ Set.range E21) = ⊤ := by
      apply Shared.generate (F := ZMod 3) (n := 2)
      intro i j hij c
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · apply Subgroup.subset_closure
        left
        refine ⟨c, ?_⟩
        apply Subtype.ext
        ext k l
        fin_cases k <;> fin_cases l <;> simp [E12, transvection_coe, Matrix.single]
      · apply Subgroup.subset_closure
        right
        refine ⟨c, ?_⟩
        apply Subtype.ext
        ext k l
        fin_cases k <;> fin_cases l <;> simp [E21, transvection_coe, Matrix.single]
      · exact absurd rfl hij
    rw [this]; trivial
  · intro F _ a b D T hD hT
    have a0 : (a : F) ≠ 0 := a.ne_zero
    rw [commutatorElement_def]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hD, hT,
      adjugate_fin_two_of, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a0] <;> field_simp <;> ring
  · decide +kernel
  · intro h
    have := th.2.2.1
    rw [h, card_top, th.2.1] at this
    omega
  · obtain ⟨e⟩ := Small.threeIso h3
    have c4 : Nat.card (Fin 4) = 4 := by simp
    let K := alternatingGroup.kleinFour (Fin 4)
    have Kn : K.Normal := alternatingGroup.normal_kleinFour c4
    have Kc : Nat.card K = 4 := alternatingGroup.kleinFour_card_of_card_eq_four c4
    have Nn : (K.map e.symm.toMonoidHom).Normal := Kn.map _ e.symm.surjective
    have Nc : Nat.card (K.map e.symm.toMonoidHom) = 4 :=
      (card_map_of_injective e.symm.injective).trans Kc
    refine ⟨⟨_, Nn, Nc⟩, fun s => ?_⟩
    have := s
    rcases Nn.eq_bot_or_eq_top with h | h
    · rw [h, card_bot] at Nc; omega
    · rw [h, card_top, Nat.card_congr e.toEquiv, nat_card_alternatingGroup] at Nc
      simp [Nat.factorial] at Nc

/-! ### Exercise 7 -/

abbrev S7 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)

def T (b : ZMod 7) : S7 := ⟨!![1, b; 0, 1], by rw [det_fin_two_of]; ring⟩
def L (b : ZMod 7) : S7 := ⟨!![1, 0; b, 1], by rw [det_fin_two_of]; ring⟩
def g7 : S7 := ⟨!![2, 0; 0, 4], by rw [det_fin_two_of]; decide⟩
def w7 : S7 := ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; decide⟩
def d7 : S7 := ⟨!![3, 0; 0, 5], by rw [det_fin_two_of]; decide⟩
def u7 : S7 := w7⁻¹ * (d7 * w7 * d7⁻¹)

/-- x.grp.linear.psl-simple.07.solution -/
theorem ex07 :
    -- (a)
    ((∀ y, ⁅g7, T y⁆ = T 1 ↔ y = 5) ∧ T 1 = g7 * (T 5 * g7⁻¹ * (T 5)⁻¹)) ∧
    -- (b)
    (d7.val.det = 1 ∧
      (∀ M : S7, (d7 * M * d7⁻¹).val 0 1 = 2 * M.val 0 1 ∧
        (d7 * M * d7⁻¹).val 1 0 = 4 * M.val 1 0) ∧
      (d7 * w7 * d7⁻¹).val = !![0, -2; 4, 0] ∧
      (w7⁻¹).val = !![0, 1; -1, 0] ∧
      u7.val = !![4, 0; 0, 2] ∧
      ⁅u7, T 1⁆ = T 1 ∧
      T 1 = w7⁻¹ * (d7 * w7 * d7⁻¹) * ((T 1 * d7) * w7⁻¹ * (T 1 * d7)⁻¹) *
        (T 1 * w7 * (T 1)⁻¹)) ∧
    -- (c)
    (∀ N : Subgroup S7, N.Normal → w7 ∈ N → N = ⊤) := by
  have four : T 1 = w7⁻¹ * (d7 * w7 * d7⁻¹) * ((T 1 * d7) * w7⁻¹ * (T 1 * d7)⁻¹) *
        (T 1 * w7 * (T 1)⁻¹) := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨d7.2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, four⟩, ?_⟩
  intro N hN hw
  have h1 : T 1 ∈ N := by
    rw [four]
    exact N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem hw) (hN.conj_mem _ hw _))
      (hN.conj_mem _ (N.inv_mem hw) _)) (hN.conj_mem _ hw _)
  have pw : ∀ z : ZMod 7, ∃ m : Fin 7, T 1 ^ (m : ℕ) = T z := by decide +kernel
  have hT : ∀ z, T z ∈ N := fun z => by
    obtain ⟨m, hm⟩ := pw z
    exact hm ▸ N.pow_mem h1 _
  have low : ∀ z : ZMod 7, w7 * T z * w7⁻¹ = L (-z) := by decide +kernel
  have hL : ∀ z, L z ∈ N := fun z => by
    have := hN.conj_mem _ (hT (-z)) w7
    rwa [low, neg_neg] at this
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Shared.generate (F := ZMod 7) (n := 2)
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have e : transvection hij c = T c := by
      apply Subtype.ext
      ext k l
      fin_cases k <;> fin_cases l <;> simp [T, transvection_coe, Matrix.single]
    exact e ▸ hT c
  · have e : transvection hij c = L c := by
      apply Subtype.ext
      ext k l
      fin_cases k <;> fin_cases l <;> simp [L, transvection_coe, Matrix.single]
    exact e ▸ hL c
  · exact absurd rfl hij

/-! ### Exercise 8 -/

lemma kernelCase (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n) (hf : Shared.Good n F)
    {H : Type*} [Group H] (φ : SL(n,F) →* H) :
    (φ.ker ≤ center SL(n,F) ∧ Nat.card PSL(n,F) ∣ Nat.card φ.range) ∨ φ.ker = ⊤ := by
  rcases (Normal.sl hn hf φ.ker).mp inferInstance with h | h
  · left
    refine ⟨h, ?_⟩
    rw [← index_ker]
    exact index_dvd_of_le h
  · exact Or.inr h

lemma subgroupsSL (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (H : Subgroup SL(2,ZMod p)) (hm : 2 ≤ H.index) :
    let φ := MulAction.toPermHom SL(2,ZMod p) (SL(2,ZMod p) ⧸ H)
    φ.ker ≤ H ∧ φ.ker ≤ center SL(2,ZMod p) ∧
    (Nat.card φ.range = Nat.card SL(2,ZMod p) ∨
      2 * Nat.card φ.range = Nat.card SL(2,ZMod p)) ∧
    Nat.card PSL(2,ZMod p) ∣ Nat.card φ.range ∧
    (∀ [Fintype (SL(2,ZMod p) ⧸ H)] [DecidableEq (SL(2,ZMod p) ⧸ H)] (x : SL(2,ZMod p)),
      φ x ∈ alternatingGroup (SL(2,ZMod p) ⧸ H)) ∧
    Nat.card PSL(2,ZMod p) ∣ H.index.factorial / 2 := by
  classical
  intro φ
  have := Fintype.ofFinite (SL(2,ZMod p) ⧸ H)
  have card : Nat.card (ZMod p) = p := by simp
  have hf : Shared.Good 2 (ZMod p) := fun _ => by rw [card]; omega
  have kle : φ.ker ≤ H := by
    rw [show φ.ker = H.normalCore from (normalCore_eq_ker H).symm]
    exact normalCore_le H
  have hk : φ.ker ≤ center SL(2,ZMod p) ∧ Nat.card PSL(2,ZMod p) ∣ Nat.card φ.range := by
    rcases kernelCase (ZMod p) 2 le_rfl hf φ with h | h
    · exact h
    · exfalso
      have : H = ⊤ := top_le_iff.mp (h ▸ kle)
      rw [this, index_top] at hm
      omega
  have zc : Nat.card (center SL(2,ZMod p)) = 2 := by
    rw [centerCard (ZMod p) 2 le_rfl, card]
    rcases hp with rfl | rfl <;> decide
  have half : Nat.card φ.range = Nat.card SL(2,ZMod p) ∨
      2 * Nat.card φ.range = Nat.card SL(2,ZMod p) := by
    have e := card_mul_index φ.ker
    rw [index_ker] at e
    have d := card_dvd_of_le hk.1
    rw [zc] at d
    rcases (Nat.dvd_prime Nat.prime_two).mp d with d | d
    · left; rw [d, one_mul] at e; exact e
    · right; rw [d] at e; exact e
  have alt : ∀ [Fintype (SL(2,ZMod p) ⧸ H)] [DecidableEq (SL(2,ZMod p) ⧸ H)],
      φ.range ≤ alternatingGroup (SL(2,ZMod p) ⧸ H) := by
    intro _ _
    rintro _ ⟨x, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    have : commutator SL(2,ZMod p) ≤ (Equiv.Perm.sign.comp φ).ker :=
      Group.Abelianization.commutator_le_ker _
    rw [Shared.perfect le_rfl hf] at this
    exact this (mem_top x)
  have nt : Nontrivial (SL(2,ZMod p) ⧸ H) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    change 1 < H.index
    omega
  have dv : Nat.card PSL(2,ZMod p) ∣ H.index.factorial / 2 := by
    have := hk.2.trans (card_dvd_of_le alt)
    rwa [nat_card_alternatingGroup] at this
  refine ⟨kle, hk.1, half, hk.2, ?_, dv⟩
  intro _ _ x
  exact alt ⟨x, rfl⟩

/-- x.grp.linear.psl-simple.08.solution -/
theorem ex08 :
    -- (a)
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n → Shared.Good n F →
      ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card PSL(n,F) →
        ∀ φ : SL(n,F) →* H, φ = 1) ∧
    -- (b)
    (∀ H : Subgroup SL(2,ZMod 5), 2 ≤ H.index →
      Nat.card PSL(2,ZMod 5) ∣ H.index.factorial / 2 ∧ 5 ≤ H.index) ∧
    (∀ H : Subgroup SL(2,ZMod 7), 2 ≤ H.index →
      Nat.card PSL(2,ZMod 7) ∣ H.index.factorial / 2 ∧ 7 ≤ H.index) ∧
    Nat.card PSL(2,ZMod 5) = 60 ∧ Nat.card PSL(2,ZMod 7) = 168 ∧
    -- the action on the cosets
    type_of% @subgroupsSL := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have c5 : Nat.card PSL(2,ZMod 5) = 60 := by
    rw [(Orders.formula (ZMod 5) (n := 2) le_rfl).2, Orders.two (by simp)]
    simp
  have c7 : Nat.card PSL(2,ZMod 7) = 168 := by
    rw [(Orders.formula (ZMod 7) (n := 2) le_rfl).2, Orders.two (by simp)]
    simp
  refine ⟨?_, ?_, ?_, c5, c7, @subgroupsSL⟩
  · intro F _ _ n hn hf H _ _ small φ
    rcases kernelCase F n hn hf φ with h | h
    · have := Nat.le_of_dvd Nat.card_pos h.2
      have := card_le_card_group φ.range
      omega
    · exact MonoidHom.ker_eq_top_iff.mp h
  · intro H hm
    have d := (subgroupsSL 5 (Or.inl rfl) H hm).2.2.2.2.2
    refine ⟨d, ?_⟩
    rw [c5] at d
    by_contra h
    have : H.index = 2 ∨ H.index = 3 ∨ H.index = 4 := by omega
    rcases this with e | e | e <;> rw [e] at d <;> revert d <;> decide
  · intro H hm
    have d := (subgroupsSL 7 (Or.inr rfl) H hm).2.2.2.2.2
    refine ⟨d, ?_⟩
    rw [c7] at d
    by_contra h
    have : H.index = 2 ∨ H.index = 3 ∨ H.index = 4 ∨ H.index = 5 ∨ H.index = 6 := by omega
    rcases this with e | e | e | e | e <;> rw [e] at d <;> revert d <;> decide

/-! ### Exercise 9 -/

lemma sqOne (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (A : SL(2,F)) (h : A ^ 2 = 1) :
    A = 1 ∨ A = -1 := by
  have hi : A = A⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two, h])
  have hv : A.val = adjugate A.val := by
    conv_lhs => rw [hi]
    exact Matrix.SpecialLinearGroup.coe_inv A
  rw [adjugate_fin_two] at hv
  have h00 : A.val 0 0 = A.val 1 1 := by simpa using congrFun (congrFun hv 0) 0
  have h01 : A.val 0 1 = -A.val 0 1 := by simpa using congrFun (congrFun hv 0) 1
  have h10 : A.val 1 0 = -A.val 1 0 := by simpa using congrFun (congrFun hv 1) 0
  have z : ∀ x : F, x = -x → x = 0 := fun x hx => by
    have : (2 : F) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp this).resolve_left h2
  have b := z _ h01
  have c := z _ h10
  have d := A.2
  rw [det_fin_two, b, c, ← h00, zero_mul, sub_zero] at d
  rcases mul_self_eq_one_iff.mp d with a | a
  · left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, ← h00]
  · right
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, ← h00]

/-- x.grp.linear.psl-simple.09.solution -/
theorem ex09 (F : Type) [Field F] [Finite F] (hq : Odd (Nat.card F)) :
    -- (a)
    ((∀ A : SL(2,F), A ^ 2 = 1 → A = 1 ∨ A = -1) ∧ (-1 : SL(2,F)) ≠ 1 ∧
      (∀ A : SL(2,F), orderOf A = 2 ↔ A = -1)) ∧
    -- (b)
    ((∀ H : Subgroup SL(2,F), ¬ Nonempty (H ≃* PSL(2,F))) ∧
      Nat.card PSL(2,F) = Nat.card F * (Nat.card F ^ 2 - 1) / 2 ∧
      8 ∣ Nat.card F ^ 2 - 1 ∧ 2 ∣ Nat.card PSL(2,F) ∧
      center PSL(2,F) = ⊥) ∧
    -- (c)
    (¬ Nonempty (SL(2,F) ≃* PSL(2,F) × Multiplicative (ZMod 2))) ∧
    -- closing remark
    (5 ≤ Nat.card F → commutator SL(2,F) = ⊤ ∧ IsSimpleGroup PSL(2,F) ∧
      Nat.card (center SL(2,F)) = 2) := by
  have := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hc : ringChar F = 2 := by
      have : ringChar F ∣ 2 := ringChar.dvd (by simpa using h)
      rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
      · exact absurd h1 (CharP.ringChar_ne_one)
      · exact h1
    have := FiniteField.even_card_iff_char_two.mp hc
    rw [← Nat.card_eq_fintype_card, ← Nat.even_iff] at this
    exact (Nat.not_even_iff_odd.mpr hq) this
  have ne : (-1 : SL(2,F)) ≠ 1 := by
    intro h
    have := congrArg (fun A : SL(2,F) => A.val 0 0) h
    simp at this
    exact h2 (by linear_combination -this)
  have ord : ∀ A : SL(2,F), orderOf A = 2 ↔ A = -1 := by
    intro A
    rw [orderOf_eq_prime_iff]
    constructor
    · rintro ⟨a, b⟩
      exact (sqOne F h2 A a).resolve_left b
    · rintro rfl
      exact ⟨by simp, ne⟩
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  have h8 : 8 ∣ Nat.card F ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hq
  have cp : Nat.card PSL(2,F) = Nat.card F * (Nat.card F ^ 2 - 1) / 2 := by
    rw [(Orders.formula F (n := 2) le_rfl).2, Orders.two (by omega)]
    have : Nat.gcd 2 (Nat.card F - 1) = 2 := by
      apply Nat.gcd_eq_left
      obtain ⟨k, hk⟩ := hq
      omega
    rw [this]
  have even : 2 ∣ Nat.card PSL(2,F) := by
    rw [cp]
    obtain ⟨k, hk⟩ := h8
    have e : Nat.card F * (Nat.card F ^ 2 - 1) = 2 * (2 * (2 * (Nat.card F * k))) := by
      rw [hk]; ring
    rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
    exact dvd_mul_right _ _
  have cz : center PSL(2,F) = ⊥ :=
    (Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines.certificate F 2
      (by omega)).2.2.1
  have noH : ∀ H : Subgroup SL(2,F), ¬ Nonempty (H ≃* PSL(2,F)) := by
    rintro H ⟨e⟩
    have he : 2 ∣ Nat.card H := by rw [Nat.card_congr e.toEquiv]; exact even
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 he
    have xm : (x : SL(2,F)) = -1 := (ord _).mp (by rwa [Subgroup.orderOf_coe])
    have xc : x ∈ center H := by
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, xm]
      simp
    have ec : e x ∈ center PSL(2,F) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp xc z]
    rw [cz, mem_bot, EmbeddingLike.map_eq_one_iff] at ec
    rw [ec, orderOf_one] at hx
    omega
  refine ⟨⟨sqOne F h2, ne, ord⟩, ⟨noH, cp, h8, even, cz⟩, ?_, ?_⟩
  · rintro ⟨e⟩
    let f : PSL(2,F) →* SL(2,F) :=
      e.symm.toMonoidHom.comp (MonoidHom.inl PSL(2,F) (Multiplicative (ZMod 2)))
    have inj : Function.Injective f := fun a b h =>
      congrArg Prod.fst (e.symm.injective h)
    exact noH f.range ⟨(MonoidHom.ofInjective inj).symm⟩
  · intro h5
    have hf : Shared.Good 2 F := fun _ => by omega
    refine ⟨Shared.perfect le_rfl hf, Shared.simple le_rfl hf, ?_⟩
    rw [centerCard F 2 le_rfl]
    apply Nat.gcd_eq_left
    obtain ⟨k, hk⟩ := hq
    omega

end Arche.Lessons.Sol.L4.B36
