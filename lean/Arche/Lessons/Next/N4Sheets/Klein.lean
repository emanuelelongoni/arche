import Arche.Lessons.Next.N4Sheets.TorusCoverings
import Arche.Lessons.Next.N4Turns.TorusCurves

/-!
`x.top.sheets.klein`: the Klein bottle as the plane modulo the group of the maps
`(x, y) ↦ (x + m, (-1)^m y + n)`, and its coverings with two sheets.
-/

namespace Arche.Lessons.Next.N4Sheets.Klein
open Set _root_.Topology SharedC Arche.Lessons.Coverings
open TorusCoverings (T Plane one_le_abs)

noncomputable section

universe u

/-- The sign `(-1)^m` as an integer. -/
def sg (m : ℤ) : ℤ := (m.negOnePow : ℤˣ)
lemma sg_cast (m : ℤ) : (sg m : ℝ) = (-1) ^ m := Int.cast_negOnePow ℝ m
lemma sg_add (m n : ℤ) : sg (m + n) = sg m * sg n := by simp [sg, Int.negOnePow_add]
lemma sg_sq (m : ℤ) : sg m * sg m = 1 := by
  rw [← sg_add]; simp [sg, Int.negOnePow_even _ (Even.add_self m)]
lemma sg_even {m : ℤ} (h : Even m) : sg m = 1 := by simp [sg, Int.negOnePow_even _ h]
lemma sg_two (m : ℤ) : (sg m : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [sg, h]
lemma sq (m : ℤ) : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
  rw [← sg_cast]; exact_mod_cast sg_sq m

/-- The map `(x, y) ↦ (x + m, (-1)^m y + n)`. -/
def glide (m n : ℤ) : Equiv.Perm Plane where
  toFun x := (x.1 + m, (-1) ^ m * x.2 + n)
  invFun x := (x.1 - m, (-1) ^ m * (x.2 - n))
  left_inv x := by ext <;> simp [← mul_assoc, sq]
  right_inv x := by ext <;> simp [← mul_assoc, sq]

lemma glide_apply (m n : ℤ) (x : Plane) : glide m n x = (x.1 + m, sg m * x.2 + n) := by
  rw [sg_cast]; rfl

/-- First `(m', n')`, then `(m, n)`. -/
lemma glide_mul (m n m' n' : ℤ) : glide m n * glide m' n' = glide (m + m') (sg m * n' + n) := by
  ext x <;> simp only [Equiv.Perm.mul_apply, glide_apply, sg_add] <;> push_cast <;> ring

lemma glide_one : glide 0 0 = 1 := by
  ext x <;> simp [glide_apply, sg]

/-- The group `K`. -/
def K : Subgroup (Equiv.Perm Plane) where
  carrier := {f | ∃ m n, f = glide m n}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨_, _, glide_mul ..⟩
  one_mem' := ⟨0, 0, glide_one.symm⟩
  inv_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -(sg m * n), inv_eq_of_mul_eq_one_right ?_⟩
    rw [glide_mul, ← glide_one, add_neg_cancel, mul_neg, ← mul_assoc, sg_sq, one_mul, neg_add_cancel]

/-- The element `(m, n)` of `K`. -/
def k (m n : ℤ) : K := ⟨glide m n, m, n, rfl⟩
/-- The integers `m` and `n` of an element, read off at the origin. -/
def M (g : K) : ℤ := ⌊(g.1 (0, 0)).1⌋
def N (g : K) : ℤ := ⌊(g.1 (0, 0)).2⌋

@[simp] lemma M_k (m n : ℤ) : M (k m n) = m := by simp [M, k, glide_apply]
@[simp] lemma N_k (m n : ℤ) : N (k m n) = n := by simp [N, k, glide_apply]
lemma k_onto (g : K) : ∃ m n, g = k m n := by
  obtain ⟨_, m, n, rfl⟩ := g
  exact ⟨m, n, rfl⟩
lemma k_mul (m n m' n' : ℤ) : k m n * k m' n' = k (m + m') (sg m * n' + n) :=
  Subtype.ext (glide_mul ..)
lemma k_smul (m n : ℤ) (x : Plane) : k m n • x = (x.1 + m, sg m * x.2 + n) := glide_apply ..

/-- The Klein bottle. -/
abbrev Q := Quotient (MulAction.orbitRel K Plane)
abbrev proj : Plane → Q := Quotient.mk _

/-- Step 1: small discs are moved off themselves. -/
lemma hq : IsQuotientCoveringMap proj K := by
  refine moved isQuotientMap_quotient_mk' ⟨fun g => ?_⟩ Quotient.eq fun g hg x => ?_
  · obtain ⟨m, n, rfl⟩ := k_onto g
    simp only [k_smul]; fun_prop
  · obtain ⟨m, n, rfl⟩ := k_onto g
    rw [k_smul, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    by_cases hm : m = 0
    · subst hm
      have hn : n ≠ 0 := by rintro rfl; exact hg (Subtype.ext glide_one)
      refine le_max_of_le_right ?_
      rw [sg_even Even.zero, Int.cast_one, one_mul, add_sub_cancel_left]
      exact one_le_abs hn
    · exact le_max_of_le_left (one_le_abs hm)

instance : LocallyPathConnectedSpace Q := hq.toIsQuotientMap.locallyPathConnectedSpace
instance : PathConnectedSpace Q := hq.surjective.pathConnectedSpace hq.continuous

/-! ### Step 2 -/

/-- `K → ℤ/2`, `(m, n) ↦ αm + βn`. -/
def par (α β : ZMod 2) : K →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun g => .ofAdd (α * M g + β * N g)) fun g g' => by
    obtain ⟨m, n, rfl⟩ := k_onto g
    obtain ⟨m', n', rfl⟩ := k_onto g'
    rw [← ofAdd_add, k_mul]
    simp only [M_k, N_k]
    push_cast
    rw [sg_two]
    ring_nf

lemma par_k (α β : ZMod 2) (m n : ℤ) : par α β (k m n) = .ofAdd (α * m + β * n) := by
  simp [par]

/-- The elements `(1,0)` and `(0,1)` generate `K`. -/
lemma gen (m n : ℤ) : k m n = k 0 1 ^ n * k 1 0 ^ m := by
  have a (n : ℤ) : k 0 1 ^ n = k 0 n := by
    induction n using Int.induction_on with
    | zero => exact (Subtype.ext glide_one).symm
    | succ n ih => rw [zpow_add_one, ih, k_mul]; congr 1; simp [sg_even Even.zero, add_comm]
    | pred n ih =>
      rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul, k_mul]; congr 1; simp [sg_even Even.zero]
  have b (m : ℤ) : k 1 0 ^ m = k m 0 := by
    induction m using Int.induction_on with
    | zero => exact (Subtype.ext glide_one).symm
    | succ n ih => rw [zpow_add_one, ih, k_mul]; congr 1; simp
    | pred n ih => rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul, k_mul]; congr 1 <;> simp
  rw [a, b, k_mul]
  congr 1 <;> simp

/-- A homomorphism to `ℤ/2` is determined by its values at the generators. -/
lemma determined (φ : K →* Multiplicative (ZMod 2)) :
    φ = par (φ (k 1 0)).toAdd (φ (k 0 1)).toAdd := by
  ext g
  obtain ⟨m, n, rfl⟩ := k_onto g
  rw [par_k]
  conv_lhs => rw [gen, map_mul, map_zpow, map_zpow]
  simp [mul_comm, add_comm]

/-- A subgroup of index `2` is the kernel of a homomorphism to `ℤ/2`. -/
lemma kernel {Λ : Subgroup K} (h : Λ.index = 2) :
    ∃ φ : K →* Multiplicative (ZMod 2), φ.ker = Λ := by
  classical
  refine ⟨MonoidHom.mk' (fun g => if g ∈ Λ then 1 else .ofAdd 1) fun a b => ?_, ?_⟩
  · have := Subgroup.mul_mem_iff_of_index_two h (a := a) (b := b)
    by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ <;> simp [ha, hb, this]; rfl
  · ext g
    rw [MonoidHom.mem_ker, MonoidHom.mk'_apply]
    by_cases hg : g ∈ Λ
    · simp [hg]
    · simp only [hg, ite_false, iff_false]
      decide

/-- The three subgroups: `m` even, `n` even, `m + n` even. -/
def H : Fin 3 → Subgroup K := ![(par 1 0).ker, (par 0 1).ker, (par 1 1).ker]

lemma even_iff (m : ℤ) : (m : ZMod 2) = 0 ↔ Even m := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; rfl

lemma H₀ (m n : ℤ) : k m n ∈ H 0 ↔ Even m := by
  change par 1 0 (k m n) = 1 ↔ _
  rw [par_k, ← even_iff, ofAdd_eq_one]; simp
lemma H₁ (m n : ℤ) : k m n ∈ H 1 ↔ Even n := by
  change par 0 1 (k m n) = 1 ↔ _
  rw [par_k, ← even_iff, ofAdd_eq_one]; simp
lemma H₂ (m n : ℤ) : k m n ∈ H 2 ↔ Even (m + n) := by
  change par 1 1 (k m n) = 1 ↔ _
  rw [par_k, ← even_iff, ofAdd_eq_one]; simp

lemma H_two (i) : (H i).index = 2 := by
  have a (α β) (g : K) (hg : par α β g = .ofAdd 1) : (par α β).ker.index = 2 := by
    rw [Subgroup.index_ker]
    have : (par α β).range = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      have : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
      rcases this x with rfl | rfl
      · exact one_mem _
      · exact ⟨g, hg⟩
    rw [this]
    simp
  fin_cases i
  · exact a _ _ (k 1 0) (by rw [par_k]; simp)
  · exact a _ _ (k 0 1) (by rw [par_k]; simp)
  · exact a _ _ (k 1 0) (by rw [par_k]; simp)

instance (i) : (H i).Normal := Subgroup.normal_of_index_eq_two (H_two i)

lemma H_inj : Function.Injective H := by
  intro i j h
  have p := SetLike.ext_iff.mp h (k 1 0)
  have p' := SetLike.ext_iff.mp h (k 0 1)
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; revert p p'; simp [H₀, H₁, H₂])

lemma H_all {Λ : Subgroup K} (h : Λ.index = 2) : ∃ i, H i = Λ := by
  obtain ⟨φ, rfl⟩ := kernel h
  rw [determined φ] at h ⊢
  have c : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases c (φ (k 1 0)).toAdd with a | a <;> rcases c (φ (k 0 1)).toAdd with b | b <;>
    rw [a, b] at h ⊢
  · have : (par 0 0).ker = ⊤ := by
      refine eq_top_iff.mpr fun g _ => ?_
      obtain ⟨m, n, rfl⟩ := k_onto g
      rw [MonoidHom.mem_ker, par_k]; simp
    rw [this, Subgroup.index_top] at h
    omega
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-! ### Step 3 -/

/-- For even `m` the elements are translations by `2ℤ × ℤ`, and `(x, y) ↦ (x/2, y)` carries them to
those of `ℤ²`. -/
theorem torus : Nonempty (Orb Plane (H 0) ≃ₜ T) := by
  let half : Plane ≃ₜ Plane := (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num)).prodCongr (.refl ℝ)
  have hh (x : Plane) : half x = (x.1 * 2⁻¹, x.2) := rfl
  obtain ⟨F, -⟩ := glue (restrict hq (H 0)).toIsQuotientMap
    (TorusCoverings.q_quot.comp half.isQuotientMap) fun a b => by
      refine (mk_eq _ a b).trans (Iff.trans ?_ TorusCoverings.q_eq.symm)
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨m, n, rfl⟩ := k_onto g
        have e := (H₀ m n).mp hg
        obtain ⟨l, rfl⟩ := id e
        refine ⟨.ofAdd ![l, n], ?_⟩
        rw [k_smul, sg_even e, hh, hh, TorusCoverings.smul_def]
        ext <;> simp
        ring
      · rintro ⟨g, hg⟩
        have e : Even (g.toAdd 0 + g.toAdd 0) := ⟨_, rfl⟩
        refine ⟨k (g.toAdd 0 + g.toAdd 0) (g.toAdd 1), (H₀ _ _).mpr e, half.injective ?_⟩
        rw [← hg, k_smul, sg_even e, hh, hh, TorusCoverings.smul_def]
        ext <;> simp
        ring
  exact ⟨F⟩

lemma torus_comm (z : T) (a b : FundamentalGroup T z) : a * b = b * a := by
  obtain ⟨f⟩ := N4Turns.TorusCurves.torus_group z.1 z.2
  exact f.injective (by rw [map_mul, map_mul, mul_comm])

/-- The other two subgroups are not commutative. -/
theorem not_torus {i : Fin 3} (hi : i ≠ 0) : IsEmpty (Orb Plane (H i) ≃ₜ T) := by
  refine ⟨fun F => ?_⟩
  let x : Orb Plane (H i) := ⟦(0, 0)⟧
  obtain ⟨f⟩ := group (restrict hq (H i)) x
  obtain ⟨g⟩ := N4Turns.SharedGroups.homeo_group F x
  have com (a b : H i) : a * b = b * a :=
    (f.symm.trans g).injective (by rw [map_mul, map_mul, torus_comm])
  have com (a b : K) (ha : a ∈ H i) (hb : b ∈ H i) : a * b = b * a :=
    congrArg Subtype.val (com ⟨a, ha⟩ ⟨b, hb⟩)
  have sg1 : sg 1 = -1 := by simp [sg]
  have sg0 : sg 0 = 1 := sg_even Even.zero
  fin_cases i
  · exact hi rfl
  · have := congrArg N (com (k 1 0) (k 0 2) ((H₁ _ _).mpr (by decide)) ((H₁ _ _).mpr (by decide)))
    simp [k_mul, sg1, sg0] at this
  · have := congrArg N (com (k 1 1) (k 0 2) ((H₂ _ _).mpr (by decide)) ((H₂ _ _).mpr (by decide)))
    simp [k_mul, sg1, sg0] at this

/-- `K` is not commutative. -/
lemma K_not : ¬ ∀ a b : K, a * b = b * a := fun com => by
  have := congrArg N (com (k 1 0) (k 0 1))
  simp [k_mul, sg, Int.negOnePow_even _ Even.zero] at this

lemma Q_not (x : Q) : ¬ ∀ a b : FundamentalGroup Q x, a * b = b * a := fun com => by
  obtain ⟨f⟩ := group hq x
  exact K_not fun a b => f.symm.injective (by rw [map_mul, map_mul, com])

/-- Certifies `x.top.sheets.klein.solution`, parts (a), (b) and (c). -/
theorem klein :
    -- (a)
    IsCoveringMap proj ∧
    (∀ x : Q, Nonempty (FundamentalGroup Q x ≃* K) ∧
      ¬ ∀ a b : FundamentalGroup Q x, a * b = b * a) ∧
    -- (b) the subgroups of index two, and the coverings that belong to them
    ((∀ m n, k m n ∈ H 0 ↔ Even m) ∧ (∀ m n, k m n ∈ H 1 ↔ Even n) ∧
      (∀ m n, k m n ∈ H 2 ↔ Even (m + n)) ∧ Function.Injective H ∧
      ∀ Λ : Subgroup K, Λ.index = 2 ↔ ∃ i, H i = Λ) ∧
    ((∀ i, Sheeted (down hq (H i)) 2) ∧
      (∀ i j, Iso (down hq (H i)) (down hq (H j)) → i = j) ∧
      ∀ (D : Type u) [TopologicalSpace D] (r : D → Q), Sheeted r 2 →
        ∃ i, Iso r (down hq (H i)) ∧ (Nonempty (D ≃ₜ T) ↔ i = 0)) ∧
    -- (c)
    ¬ ∃ p : Q → T, IsCoveringMap p := by
  refine ⟨FreeQuotient.covering hq, fun x => ⟨group hq x, Q_not x⟩,
    ⟨H₀, H₁, H₂, H_inj, fun Λ => ⟨H_all, ?_⟩⟩, ⟨fun i => ?_, fun i j h => ?_, fun D _ r hr => ?_⟩, ?_⟩
  · rintro ⟨i, rfl⟩
    exact H_two i
  · have := sheeted hq (H i)
    rwa [H_two] at this
  · exact H_inj ((same hq _ _).mp h)
  · obtain ⟨Λ, hΛ, iso⟩ := every hq two_ne_zero hr
    obtain ⟨i, rfl⟩ := H_all hΛ
    refine ⟨i, iso, ?_⟩
    obtain ⟨F, -⟩ := iso
    constructor
    · rintro ⟨J⟩
      by_contra hi
      exact (not_torus hi).false (F.symm.trans J)
    · rintro rfl
      exact torus.map F.trans
  · rintro ⟨p, hp⟩
    let x : Q := proj (0, 0)
    refine Q_not x fun a b => FibreAction.injective hp x ?_
    rw [map_mul, map_mul]
    exact torus_comm _ _ _

end

end Arche.Lessons.Next.N4Sheets.Klein
