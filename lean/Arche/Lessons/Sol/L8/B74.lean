import Mathlib

/-!
Solutions of exercises 06 to 13 on fibres of homomorphisms and orbit maps being cosets.
-/

namespace Arche.Lessons.Sol.L8.B74

open Matrix
open scoped Pointwise

/-! ### 06: a map preserving identity and inverses with unequal fibres -/

/-- The map `C₃ → C₂` with `e ↦ e` and `a, a² ↦ b`. -/
def f6 (x : Multiplicative (ZMod 3)) : Multiplicative (ZMod 2) :=
  if x = 1 then 1 else Multiplicative.ofAdd 1

lemma small_fibres {G H : Type*} [Group G] [Group H] [Finite G] (hG : Nat.card G ≤ 2)
    (f : G → H) (y z : H) (hy : (f ⁻¹' {y}).Nonempty) (hz : (f ⁻¹' {z}).Nonempty) :
    Nat.card (f ⁻¹' {y}) = Nat.card (f ⁻¹' {z}) := by
  by_cases hyz : y = z
  · rw [hyz]
  have key : ∀ u v : H, u ≠ v → (f ⁻¹' {u}).Nonempty → (f ⁻¹' {v}).Nonempty →
      (f ⁻¹' {u}).ncard = 1 := by
    intro u v huv hu hv
    have hd : Disjoint (f ⁻¹' {u}) (f ⁻¹' {v}) :=
      Disjoint.preimage f (Set.disjoint_singleton.2 huv)
    have h1 := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
    have h2 : (f ⁻¹' {u} ∪ f ⁻¹' {v}).ncard ≤ Nat.card G := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have h3 := (Set.ncard_pos (Set.toFinite _)).2 hu
    have h4 := (Set.ncard_pos (Set.toFinite _)).2 hv
    omega
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, key y z hyz hy hz, key z y (Ne.symm hyz) hz hy]

/-- `x.tech.fibres-are-cosets.06.solution` -/
theorem ex06 :
    (Nat.card (Multiplicative (ZMod 3)) = 3 ∧ Nat.card (Multiplicative (ZMod 2)) = 2 ∧
      f6 1 = 1 ∧ (∀ g, f6 g⁻¹ = (f6 g)⁻¹) ∧
      Nat.card (f6 ⁻¹' {1}) = 1 ∧ Nat.card (f6 ⁻¹' {Multiplicative.ofAdd 1}) = 2 ∧
      (∃ a b, f6 (a * b) ≠ f6 a * f6 b)) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G], Nat.card G ≤ 2 → ∀ f : G → H, f 1 = 1 →
      (∀ g, f g⁻¹ = (f g)⁻¹) → ∀ y z : H, (f ⁻¹' {y}).Nonempty → (f ⁻¹' {z}).Nonempty →
        Nat.card (f ⁻¹' {y}) = Nat.card (f ⁻¹' {z})) := by
  refine ⟨⟨by simp, by simp, by decide, by decide, ?_, ?_,
    ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, by decide⟩⟩, ?_⟩
  · change Nat.card {x // f6 x = 1} = 1
    rw [Nat.card_eq_fintype_card]; decide
  · change Nat.card {x // f6 x = Multiplicative.ofAdd 1} = 2
    rw [Nat.card_eq_fintype_card]; decide
  · intro G H _ _ _ hG f _ _ y z hy hz
    exact small_fibres hG f y z hy hz

/-! ### 07: a transitive action of a group of order 24 on 6 points -/

lemma transporter_eq {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : G) (hh : h • x = y) :
    {g : G | g • x = y} = h • (MulAction.stabilizer G x : Set G) := by
  ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
    smul_eq_mul, mul_smul, inv_smul_eq_iff, hh]
  rfl

lemma card_transporter {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : G) (hh : h • x = y) :
    Nat.card {g : G | g • x = y} = Nat.card (MulAction.stabilizer G x) := by
  rw [transporter_eq x y h hh, Nat.card_coe_set_eq, Set.ncard_smul_set, ← Nat.card_coe_set_eq]
  rfl

lemma card_eq_mul_stab {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (x : X) : Nat.card G = Nat.card X * Nat.card (MulAction.stabilizer G x) := by
  have h := MulAction.index_stabilizer_of_transitive G x
  rw [← h, mul_comm, Subgroup.card_mul_index]

/-- The two-element subsets of a four-element set. -/
abbrev Pairs : Type := {s : Finset (Fin 4) // s.card = 2}

instance : MulAction (Equiv.Perm (Fin 4)) Pairs where
  smul g s := ⟨s.1.map g.toEmbedding, by rw [Finset.card_map]; exact s.2⟩
  one_smul s := Subtype.ext (by
    exact Finset.map_refl)
  mul_smul g h s := Subtype.ext (by
    change s.1.map (g * h).toEmbedding = (s.1.map h.toEmbedding).map g.toEmbedding
    rw [Finset.map_map]; rfl)

/-- `x.tech.fibres-are-cosets.07.solution` -/
theorem ex07 :
    (∀ (G X : Type*) [Group G] [MulAction G X] [MulAction.IsPretransitive G X],
      Nat.card G = 24 → Nat.card X = 6 → ∀ x y : X,
        Nat.card (MulAction.stabilizer G x) = 4 ∧
        (∃ h : G, h • x = y ∧ {g : G | g • x = y} = h • (MulAction.stabilizer G x : Set G)) ∧
        Nat.card {g : G | g • x = y} = 4 ∧ Nat.card {g : G | g • x = y} ≠ 3) ∧
    (Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ Nat.card Pairs = 6 ∧
      MulAction.IsPretransitive (Equiv.Perm (Fin 4)) Pairs) := by
  refine ⟨?_, ?_, ?_, ⟨?_⟩⟩
  · intro G X _ _ _ hG hX x y
    have h4 : Nat.card (MulAction.stabilizer G x) = 4 := by
      have := card_eq_mul_stab (G := G) x
      rw [hG, hX] at this
      omega
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x y
    have hc := card_transporter x y h hh
    exact ⟨h4, ⟨h, hh, transporter_eq x y h hh⟩, hc.trans h4, by omega⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · have key : ∀ s t : Pairs, ∃ g : Equiv.Perm (Fin 4), s.1.map g.toEmbedding = t.1 := by decide
    intro s t
    obtain ⟨g, hg⟩ := key s t
    exact ⟨g, Subtype.ext hg⟩

/-! ### 08: rotations of the icosahedron -/

/-- `x.tech.fibres-are-cosets.08.solution` -/
theorem ex08 (R V : Type*) [Group R] [MulAction R V] [MulAction.IsPretransitive R V]
    (hV : Nat.card V = 12) (hstab : ∀ v : V, Nat.card (MulAction.stabilizer R v) = 5) :
    Nat.card R = 60 ∧ ∀ v w : V,
      (∃ h : R, h • v = w ∧ {g : R | g • v = w} = h • (MulAction.stabilizer R v : Set R)) ∧
      Nat.card {g : R | g • v = w} = 5 := by
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card V)).1
  obtain ⟨v₀⟩ := this
  refine ⟨?_, fun v w => ?_⟩
  · rw [card_eq_mul_stab (G := R) v₀, hV, hstab]
  · obtain ⟨h, hh⟩ := MulAction.exists_smul_eq R v w
    exact ⟨⟨h, hh, transporter_eq v w h hh⟩, (card_transporter v w h hh).trans (hstab v)⟩

/-! ### 09: the triangular group modulo the unitriangular group -/

/-- Invertible upper triangular real `2 × 2` matrices. -/
def B9 : Subgroup (GL (Fin 2) ℝ) where
  carrier := {A | A.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.coe_units_inv, Matrix.inv_def]
    simp [Matrix.adjugate_fin_two, ha]

/-- Those with both diagonal entries `1`. -/
def U9 : Subgroup B9 where
  carrier := {A | A.1.val 0 0 = 1 ∧ A.1.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    change a.val 1 0 = 0 at ha
    change b.val 1 0 = 0 at hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, h1, h2, h3, h4]
  inv_mem' := by
    rintro ⟨a, ha⟩ ⟨h1, h2⟩
    change a.val 1 0 = 0 at ha
    change a⁻¹.val 0 0 = 1 ∧ a⁻¹.val 1 1 = 1
    simp only at h1 h2
    rw [Matrix.coe_units_inv, Matrix.inv_def]
    simp [Matrix.adjugate_fin_two, Matrix.det_fin_two, ha, h1, h2]

lemma diag_ne (A : B9) : A.1.val 0 0 ≠ 0 ∧ A.1.val 1 1 ≠ 0 := by
  have h : A.1.val.det ≠ 0 := (A.1.isUnit.map Matrix.detMonoidHom).ne_zero
  have h10 : A.1.val 1 0 = 0 := A.2
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h
  exact mul_ne_zero_iff.1 h

/-- The diagonal. -/
noncomputable def δ : B9 →* ℝˣ × ℝˣ :=
  MonoidHom.mk' (fun A => (Units.mk0 _ (diag_ne A).1, Units.mk0 _ (diag_ne A).2)) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change a.val 1 0 = 0 at ha
    change b.val 1 0 = 0 at hb
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])

lemma δ_surj : Function.Surjective δ := by
  rintro ⟨a, d⟩
  have hdet : (!![(a : ℝ), 0; 0, (d : ℝ)]).det ≠ 0 := by
    simp [Matrix.det_fin_two]
  refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_⟩, ?_⟩
  · change (!![(a : ℝ), 0; 0, (d : ℝ)]) 1 0 = 0
    simp
  · refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> rfl

lemma δ_ker : δ.ker = U9 := by
  ext A
  rw [MonoidHom.mem_ker, Prod.ext_iff, Units.ext_iff, Units.ext_iff]
  rfl

/-- `x.tech.fibres-are-cosets.09.solution` -/
theorem ex09 : ∃ _ : U9.Normal, Nonempty (B9 ⧸ U9 ≃* ℝˣ × ℝˣ) ∧
    ∀ A : B9, δ ⁻¹' {δ A} = A • (U9 : Set B9) := by
  have hn : U9.Normal := δ_ker ▸ MonoidHom.normal_ker δ
  refine ⟨hn, ⟨(QuotientGroup.quotientMulEquivOfEq δ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective δ δ_surj)⟩, fun A => ?_⟩
  ext C
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_singleton_iff, ← δ_ker,
    SetLike.mem_coe, MonoidHom.mem_ker, smul_eq_mul, map_mul, map_inv, inv_mul_eq_one, eq_comm]

/-! ### 10: conjugates of a subgroup and cosets of its normaliser -/

/-- The conjugate `g H g⁻¹`. -/
def conjg {G : Type*} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

lemma conjg_mul {G : Type*} [Group G] (H : Subgroup G) (g k : G) :
    conjg H (g * k) = conjg (conjg H k) g := by
  unfold conjg
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

lemma conjg_one {G : Type*} [Group G] (H : Subgroup G) : conjg H 1 = H := by
  unfold conjg
  ext x
  simp

lemma conjg_eq_self {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    conjg H g = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  have mem : ∀ x, x ∈ conjg H g ↔ g⁻¹ * x * g ∈ H := by
    intro x
    unfold conjg
    rw [Subgroup.mem_map_equiv]
    simp
  constructor
  · intro h x
    have := mem (g * x * g⁻¹)
    rw [h] at this
    simpa [mul_assoc] using this.symm
  · intro h
    ext x
    rw [mem]
    have := h (g⁻¹ * x * g)
    simpa [mul_assoc] using this

lemma conjg_eq_iff {G : Type*} [Group G] (H : Subgroup G) (g k : G) :
    conjg H k = conjg H g ↔ g⁻¹ * k ∈ Subgroup.normalizer (H : Set G) := by
  rw [← conjg_eq_self]
  constructor
  · intro h
    rw [conjg_mul, h, ← conjg_mul, inv_mul_cancel, conjg_one]
  · intro h
    have := congrArg (fun K => conjg K g) h
    simpa [← conjg_mul] using this

/-- `x.tech.fibres-are-cosets.10.solution` -/
theorem ex10 {G : Type*} [Group G] (H : Subgroup G) :
    (∀ g k : G, conjg H k = conjg H g ↔ g⁻¹ * k ∈ Subgroup.normalizer (H : Set G)) ∧
    (∀ g : G, {k : G | conjg H k = conjg H g}
      = g • (Subgroup.normalizer (H : Set G) : Set G)) ∧
    (∃ e : G ⧸ Subgroup.normalizer (H : Set G) ≃ Set.range (conjg H),
      ∀ g : G, (e (QuotientGroup.mk g)).1 = conjg H g) ∧
    (Finite G → Nat.card (Set.range (conjg H)) = (Subgroup.normalizer (H : Set G)).index) := by
  have hex : ∃ e : G ⧸ Subgroup.normalizer (H : Set G) ≃ Set.range (conjg H),
      ∀ g : G, (e (QuotientGroup.mk g)).1 = conjg H g := by
    let F : G ⧸ Subgroup.normalizer (H : Set G) → Set.range (conjg H) :=
      Quotient.lift (fun g => ⟨conjg H g, g, rfl⟩) (fun a b hab => by
        have : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) := QuotientGroup.leftRel_apply.1 hab
        exact Subtype.ext ((conjg_eq_iff H a b).2 this).symm)
    have hF : Function.Bijective F := by
      constructor
      · intro a b
        induction a using QuotientGroup.induction_on with | _ a =>
        induction b using QuotientGroup.induction_on with | _ b =>
        intro h
        have h' : conjg H a = conjg H b := congrArg Subtype.val h
        exact QuotientGroup.eq.2 ((conjg_eq_iff H a b).1 h'.symm)
      · rintro ⟨K, g, rfl⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact ⟨Equiv.ofBijective F hF, fun g => rfl⟩
  refine ⟨conjg_eq_iff H, fun g => ?_, hex, fun _ => ?_⟩
  · ext k
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact conjg_eq_iff H g k
  · obtain ⟨e, _⟩ := hex
    rw [← Nat.card_congr e]
    rfl

/-! ### 11: subgroups of index two are normal -/

/-- `x.tech.fibres-are-cosets.11.solution` -/
theorem ex11 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 →
      (∀ g : G, g • (H : Set G) = (H : Set G) ∨ g • (H : Set G) = (H : Set G)ᶜ) ∧
      (∀ g : G, MulOpposite.op g • (H : Set G) = (H : Set G) ∨
        MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ) ∧
      (∀ g : G, g • (H : Set G) = MulOpposite.op g • (H : Set G)) ∧
      (∀ g : G, H.map (MulAut.conj g).toMonoidHom = H) ∧ H.Normal) ∧
    (∀ (G K : Type*) [Group G] [Group K] (H : Subgroup G) (f : G →* K),
      (∀ x y, f x = f y ↔ x⁻¹ * y ∈ H) → H.Normal) ∧
    ((AddSubgroup.zmultiples (2 : ZMod 4)).index = 2 ∧
      (1 : ZMod 4) ∉ AddSubgroup.zmultiples (2 : ZMod 4) ∧ addOrderOf (1 : ZMod 4) = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H hH
    have hmem := fun a b => Subgroup.mul_mem_iff_of_index_two hH (a := a) (b := b)
    have hL : ∀ g : G, (g ∈ H → g • (H : Set G) = H) ∧ (g ∉ H → g • (H : Set G) = (H : Set G)ᶜ) := by
      intro g
      constructor <;> intro hg <;> ext x <;>
        simp [Set.mem_smul_set_iff_inv_smul_mem, hmem, hg]
    have hR : ∀ g : G, (g ∈ H → MulOpposite.op g • (H : Set G) = H) ∧
        (g ∉ H → MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ) := by
      intro g
      constructor <;> intro hg <;> ext x <;>
        simp [Set.mem_smul_set_iff_inv_smul_mem, hmem, hg]
    have hn : H.Normal := Subgroup.normal_of_index_eq_two hH
    refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, hn⟩
    · by_cases hg : g ∈ H
      exacts [Or.inl ((hL g).1 hg), Or.inr ((hL g).2 hg)]
    · by_cases hg : g ∈ H
      exacts [Or.inl ((hR g).1 hg), Or.inr ((hR g).2 hg)]
    · by_cases hg : g ∈ H
      · rw [(hL g).1 hg, (hR g).1 hg]
      · rw [(hL g).2 hg, (hR g).2 hg]
    · exact (conjg_eq_self H g).2 (by rw [Subgroup.normalizer_eq_top]; trivial)
  · intro G K _ _ H f hf
    have : f.ker = H := by
      ext x
      rw [MonoidHom.mem_ker, ← map_one f, eq_comm, hf, inv_one, one_mul]
    exact this ▸ MonoidHom.normal_ker f
  · have h4 : addOrderOf (1 : ZMod 4) = 4 := ZMod.addOrderOf_one 4
    have h1 : (1 : ZMod 4) ∉ AddSubgroup.zmultiples (2 : ZMod 4) := by
      rw [← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf]
      have h2 : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
      rw [h2]
      decide
    refine ⟨?_, h1, h4⟩
    have h2 : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
    have hc := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (2 : ZMod 4))
    rw [Nat.card_zmultiples, h2, Nat.card_zmod] at hc
    omega

/-! ### 12: matrices over `𝔽₅` fixing `(1, 1)` with determinant `2` -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev F5 : Type := ZMod 5

/-- The vector `(1, 1)`. -/
def v12 : Fin 2 → F5 := ![1, 1]

lemma fix_iff (M : Matrix (Fin 2) (Fin 2) F5) :
    M *ᵥ v12 = v12 ↔ M 0 1 = 1 - M 0 0 ∧ M 1 1 = 1 - M 1 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v12, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

lemma det_of_fix (M : Matrix (Fin 2) (Fin 2) F5) (h : M *ᵥ v12 = v12) :
    M.det = M 0 0 - M 1 0 := by
  obtain ⟨h1, h2⟩ := (fix_iff M).1 h
  rw [Matrix.det_fin_two, h1, h2]
  ring

/-- The elements of the general linear group with a given determinant fixing `v`. -/
lemma card_det (d : F5) (hd : d ≠ 0) :
    Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12 ∧ A.val.det = d} = 5 := by
  let M : F5 → Matrix (Fin 2) (Fin 2) F5 := fun c => !![c + d, 1 - (c + d); c, 1 - c]
  have hfix : ∀ c, M c *ᵥ v12 = v12 := fun c => (fix_iff _).2 (by simp [M])
  have hdet : ∀ c, (M c).det = d := fun c => by
    rw [det_of_fix _ (hfix c)]
    simp [M]
  let e : F5 ≃ {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12 ∧ A.val.det = d} :=
    { toFun := fun c => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (M c) (by rw [hdet]; exact hd),
        hfix c, hdet c⟩
      invFun := fun A => A.1.val 1 0
      left_inv := fun c => rfl
      right_inv := by
        rintro ⟨A, h1, h2⟩
        apply Subtype.ext
        apply Units.ext
        change M (A.val 1 0) = A.val
        have h00 : A.val 0 0 = A.val 1 0 + d := by
          rw [det_of_fix _ h1] at h2
          linear_combination h2
        obtain ⟨h3, h4⟩ := (fix_iff _).1 h1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, h00, h3, h4] }
  rw [← Nat.card_congr e, Nat.card_zmod]

lemma card_stab : Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12} = 20 := by
  let e : {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12} ≃
      Σ d : F5ˣ, {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12 ∧ A.val.det = (d : F5)} :=
    { toFun := fun A => ⟨Matrix.GeneralLinearGroup.det A.1, A.1, A.2, rfl⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1⟩
      left_inv := fun A => rfl
      right_inv := by
        rintro ⟨d, A, h1, h2⟩
        have : Matrix.GeneralLinearGroup.det A = d := Units.ext h2
        subst this
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fun d : F5ˣ => card_det d d.ne_zero]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units]
  rfl

lemma trans12 (w : Fin 2 → F5) (hw : w ≠ 0) : ∃ A : GL (Fin 2) F5, A.val *ᵥ v12 = w := by
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1
      apply hw
      funext i
      fin_cases i <;> assumption
    have hdet : (!![1, w 0 - 1; 0, w 1]).det ≠ 0 := by
      simpa [Matrix.det_fin_two] using h1
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_⟩
    change !![1, w 0 - 1; 0, w 1] *ᵥ v12 = w
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v12]
  · have hdet : (!![0, w 0; 1, w 1 - 1]).det ≠ 0 := by
      simpa [Matrix.det_fin_two] using h0
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_⟩
    change !![0, w 0; 1, w 1 - 1] *ᵥ v12 = w
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v12]

/-- `x.tech.fibres-are-cosets.12.solution` -/
theorem ex12 :
    Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12 ∧ A.val.det = 2} = 5 ∧
    Nat.card {w : Fin 2 → F5 // w ≠ 0} = 24 ∧
    (∀ w w' : Fin 2 → F5, w ≠ 0 → w' ≠ 0 → ∃ A : GL (Fin 2) F5, A.val *ᵥ w = w') ∧
    Nat.card (GL (Fin 2) F5) = 480 ∧
    Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12} = 20 ∧
    (∀ w : Fin 2 → F5, w ≠ 0 → Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = w} = 20) ∧
    (∀ d : F5, d ≠ 0 →
      (!![1, 0; 1 - d, d] : Matrix (Fin 2) (Fin 2) F5) *ᵥ v12 = v12 ∧
      (!![1, 0; 1 - d, d] : Matrix (Fin 2) (Fin 2) F5).det = d ∧
      Nat.card {A : GL (Fin 2) F5 // A.val *ᵥ v12 = v12 ∧ A.val.det = d} = 5) ∧
    (∀ A C : GL (Fin 2) F5, A.val *ᵥ v12 = v12 →
      ((C.val *ᵥ v12 = v12 ∧ C.val.det = A.val.det) ↔
        ((A⁻¹ * C).val *ᵥ v12 = v12 ∧ (A⁻¹ * C).val.det = 1))) := by
  refine ⟨card_det 2 (by decide), ?_, ?_, ?_, card_stab, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro w w' hw hw'
    obtain ⟨A, hA⟩ := trans12 w hw
    obtain ⟨C, hC⟩ := trans12 w' hw'
    refine ⟨C * A⁻¹, ?_⟩
    rw [← hA, Matrix.mulVec_mulVec, Units.val_mul, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one, hC]
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  · intro w hw
    obtain ⟨C, hC⟩ := trans12 w hw
    rw [← card_stab]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft C⁻¹) fun A => ?_)
    rw [Equiv.coe_mulLeft, Units.val_mul, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      rw [h, ← hC, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    · intro h
      have := congrArg (C.val *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hC] at this
  · intro d hd
    have h1 : (!![1, 0; 1 - d, d] : Matrix (Fin 2) (Fin 2) F5) *ᵥ v12 = v12 :=
      (fix_iff _).2 (by simp)
    refine ⟨h1, ?_, card_det d hd⟩
    simp [Matrix.det_fin_two]
  · intro A C hA
    have hA' : (A⁻¹).val *ᵥ v12 = v12 := by
      conv_lhs => rw [← hA]
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have hinv : (A⁻¹).val.det * A.val.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    have hfix : C.val *ᵥ v12 = v12 ↔ (A⁻¹ * C).val *ᵥ v12 = v12 := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      constructor
      · intro h
        rw [h, hA']
      · intro h
        have := congrArg (A.val *ᵥ ·) h
        rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hA] at this
    have hdet : C.val.det = A.val.det ↔ (A⁻¹ * C).val.det = 1 := by
      rw [Units.val_mul, Matrix.det_mul]
      constructor
      · intro h
        rw [h, hinv]
      · intro h
        linear_combination (A.val.det) * h - C.val.det * hinv
    rw [hfix, hdet]

/-! ### 13: a group of order 25 on 11 points -/

/-- `x.tech.fibres-are-cosets.13.solution` -/
theorem ex13 (G X : Type*) [Group G] [MulAction G X] (hG : Nat.card G = 25)
    (hX : Nat.card X = 11) :
    (∀ x : X, Nat.card (MulAction.orbit G x) = 1 ∨ Nat.card (MulAction.orbit G x) = 5) ∧
    Nat.card (MulAction.fixedPoints G X) ≡ 1 [MOD 5] ∧
    ∃ x : X, ∀ g : G, g • x = x := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Finite X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).2
  have hp : IsPGroup 5 G := IsPGroup.of_card (n := 2) (by rw [hG]; norm_num)
  have horb : ∀ x : X, Nat.card (MulAction.orbit G x) = 1 ∨ Nat.card (MulAction.orbit G x) = 5 := by
    intro x
    have h1 : Nat.card (MulAction.orbit G x) ∣ 25 := by
      rw [← hG, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
      exact (MulAction.stabilizer G x).index_dvd_card
    have h2 : Nat.card (MulAction.orbit G x) ≤ 11 := by
      rw [← hX]
      exact Finite.card_subtype_le _
    have h3 : (25 : ℕ) = 5 ^ 2 := by norm_num
    rw [h3, Nat.dvd_prime_pow (by norm_num)] at h1
    obtain ⟨k, hk, he⟩ := h1
    rw [he] at h2 ⊢
    interval_cases k
    · left; rfl
    · right; rfl
    · norm_num at h2
  have hmod : Nat.card (MulAction.fixedPoints G X) ≡ 1 [MOD 5] := by
    have := (hp.card_modEq_card_fixedPoints X).symm
    rw [hX] at this
    exact this.trans (by decide)
  refine ⟨horb, hmod, ?_⟩
  have : Nat.card (MulAction.fixedPoints G X) ≠ 0 := by
    intro h
    rw [h] at hmod
    exact absurd hmod (by decide)
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_ne_zero.1 this).1
  exact ⟨x, hx⟩

end Arche.Lessons.Sol.L8.B74
