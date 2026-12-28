import Mathlib
import Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall

/-!
Certificates for the worked solutions of the exercises on derivations and Schur-Zassenhaus,
`x.grp.extensions.derivations-and-schur-zassenhaus.01` to `.08`.
-/

namespace Arche.Lessons.Sol.L5.B8

/-! ### Derivations -/

/-- The group `Z^1(Q, A)` of derivations. -/
def Z1 (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] : AddSubgroup (Q → A) where
  carrier := {d | ∀ x y, d (x * y) = d x + x • d y}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply, hf x y, hg x y, smul_add]; abel
  neg_mem' := by
    intro f hf x y
    simp only [Pi.neg_apply, hf x y, smul_neg, neg_add]

/-- The map `a ↦ d_a`. -/
def pr (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] : A →+ (Q → A) where
  toFun a x := a - x • a
  map_zero' := by funext x; simp
  map_add' a b := by funext x; simp only [Pi.add_apply, smul_add]; abel

lemma pr_le (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :
    (pr Q A).range ≤ Z1 Q A := by
  rintro _ ⟨a, rfl⟩ x y
  simp only [pr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul, smul_sub]; abel

/-- `H^1(Q, A) = Z^1 / B^1`. -/
abbrev H1 (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :=
  Z1 Q A ⧸ (pr Q A).range.addSubgroupOf (Z1 Q A)

/-! ### Exercise 1 -/

lemma units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

lemma neg_one_smul' {A : Type*} [AddCommGroup A] (a : A) : (-1 : ℤˣ) • a = -a := by
  rw [Units.smul_def]; simp

def evalZ (A : Type*) [AddCommGroup A] : Z1 ℤˣ A →+ A where
  toFun d := d.1 (-1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Z1_one {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A] (d : Z1 Q A) :
    d.1 1 = 0 := by
  have h := d.2 1 1
  rw [one_mul, one_smul] at h
  simpa using h

lemma evalZ_bij (m : ℕ) : Function.Bijective (evalZ (ZMod m)) := by
  constructor
  · intro d e h
    apply Subtype.ext; funext u
    rcases units_cases u with rfl | rfl
    · rw [Z1_one, Z1_one]
    · exact h
  · intro a
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    refine ⟨⟨fun u => if u = 1 then 0 else a, ?_⟩, ?_⟩
    · intro x y
      rcases units_cases x with rfl | rfl <;> rcases units_cases y with rfl | rfl <;>
        simp [hne, neg_one_smul']
    · show (if (-1 : ℤˣ) = 1 then (0 : ZMod m) else a) = a
      rw [ite_eq_right hne]

open DihedralGroup in
lemma zpowers_sr_mem {m : ℕ} (i : ZMod m) (x : DihedralGroup m) :
    x ∈ Subgroup.zpowers (sr i) ↔ x = 1 ∨ x = sr i := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : (sr i : DihedralGroup m) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, sr_mul_self]
    rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

open DihedralGroup in
lemma zpowers_sr_inj {m : ℕ} {i j : ZMod m}
    (h : Subgroup.zpowers (sr i) = Subgroup.zpowers (sr j)) : i = j := by
  have : (sr i : DihedralGroup m) ∈ Subgroup.zpowers (sr j) := h ▸ Subgroup.mem_zpowers _
  rcases (zpowers_sr_mem j _).1 this with h1 | h1
  · rw [one_def] at h1; cases h1
  · exact sr.inj h1

open DihedralGroup in
lemma conj_sr {m : ℕ} (i j : ZMod m) :
    (∃ g : DihedralGroup m, (Subgroup.zpowers (sr i)).map (MulAut.conj g).toMonoidHom
      = Subgroup.zpowers (sr j)) ↔ ∃ k : ZMod m, j - i = 2 * k := by
  have key : ∀ g : DihedralGroup m, (Subgroup.zpowers (sr i)).map (MulAut.conj g).toMonoidHom
      = Subgroup.zpowers (g * sr i * g⁻¹) := by
    intro g; rw [MonoidHom.map_zpowers]; rfl
  have c1 : ∀ k : ZMod m, r k * sr i * (r k)⁻¹ = sr (i - k - k) := by
    intro k; rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
  have c2 : ∀ k : ZMod m, sr k * sr i * (sr k)⁻¹ = sr (k + k - i) := by
    intro k; rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring
  constructor
  · rintro ⟨g, hg⟩
    rw [key] at hg
    cases g with
    | r k =>
      rw [c1] at hg
      have := zpowers_sr_inj hg
      exact ⟨-k, by rw [← this]; ring⟩
    | sr k =>
      rw [c2] at hg
      have := zpowers_sr_inj hg
      exact ⟨k - i, by rw [← this]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨r (-k), ?_⟩
    rw [key, c1]
    congr 2
    linear_combination -hk

open DihedralGroup in
/-- `x.grp.extensions.derivations-and-schur-zassenhaus.01.solution` -/
theorem ex01 (m : ℕ) (hm : 2 ≤ m) :
    (∀ a : ZMod m, (-1 : ℤˣ) • a = -a) ∧
    Nat.card (Z1 ℤˣ (ZMod m)) = m ∧
    Nat.card (pr ℤˣ (ZMod m)).range = m / Nat.gcd 2 m ∧
    Nat.card (H1 ℤˣ (ZMod m)) = Nat.gcd 2 m ∧
    (Odd m → Subsingleton (H1 ℤˣ (ZMod m))) ∧
    (Even m → Nonempty (H1 ℤˣ (ZMod m) ≃+ ZMod 2)) ∧
    Nat.card {H : Subgroup (DihedralGroup m) // ∃ i, H = Subgroup.zpowers (sr i)} = m ∧
    (∀ i j : ZMod m, (∃ g : DihedralGroup m,
        (Subgroup.zpowers (sr i)).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (sr j))
        ↔ ∃ k : ZMod m, j - i = 2 * k) ∧
    (Odd m → ∀ i j : ZMod m, ∃ g : DihedralGroup m,
        (Subgroup.zpowers (sr i)).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (sr j)) ∧
    (Even m → (¬ ∃ g : DihedralGroup m,
        (Subgroup.zpowers (sr (0 : ZMod m))).map (MulAut.conj g).toMonoidHom
          = Subgroup.zpowers (sr 1)) ∧
      ∀ j : ZMod m, (∃ g : DihedralGroup m,
        (Subgroup.zpowers (sr (0 : ZMod m))).map (MulAut.conj g).toMonoidHom
          = Subgroup.zpowers (sr j)) ∨ (∃ g : DihedralGroup m,
        (Subgroup.zpowers (sr (1 : ZMod m))).map (MulAut.conj g).toMonoidHom
          = Subgroup.zpowers (sr j))) := by
  have : NeZero m := ⟨by omega⟩
  let e : Z1 ℤˣ (ZMod m) ≃+ ZMod m := AddEquiv.ofBijective (evalZ (ZMod m)) (evalZ_bij m)
  have hZ : Nat.card (Z1 ℤˣ (ZMod m)) = m := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  set B := (pr ℤˣ (ZMod m)).range.addSubgroupOf (Z1 ℤˣ (ZMod m)) with hBdef
  have hmap : B.map (e : Z1 ℤˣ (ZMod m) →+ ZMod m) = AddSubgroup.zmultiples 2 := by
    have ev : ∀ d : Z1 ℤˣ (ZMod m), ∀ a, pr ℤˣ (ZMod m) a = d.1 → e d = 2 * a := by
      intro d a h
      change d.1 (-1) = 2 * a
      rw [← h]
      show a - (-1 : ℤˣ) • a = 2 * a
      rw [neg_one_smul']; ring
    ext x
    constructor
    · rintro ⟨d, ⟨a, ha⟩, rfl⟩
      change e d ∈ _
      rw [ev d a ha]
      refine ⟨(a.val : ℤ), ?_⟩
      simp [mul_comm]
    · rintro ⟨k, rfl⟩
      refine ⟨⟨pr ℤˣ (ZMod m) (k : ZMod m), pr_le _ _ ⟨_, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
      change e _ = k • (2 : ZMod m)
      rw [ev _ (k : ZMod m) rfl]
      simp [mul_comm]
  have hB : Nat.card B = m / Nat.gcd 2 m := by
    rw [Nat.card_congr (e.addSubgroupMap B).toEquiv, hmap, Nat.card_zmultiples]
    have := ZMod.addOrderOf_coe 2 (NeZero.ne m)
    rw [Nat.gcd_comm] at this
    simpa using this
  have hB' : Nat.card (pr ℤˣ (ZMod m)).range = m / Nat.gcd 2 m := by
    rw [← hB]
    exact (Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (pr_le ℤˣ (ZMod m))).toEquiv).symm
  have hH : Nat.card (H1 ℤˣ (ZMod m)) = Nat.gcd 2 m := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup B
    rw [hZ, hB] at h
    have hd : Nat.gcd 2 m ∣ m := Nat.gcd_dvd_right _ _
    have hpos : 0 < m / Nat.gcd 2 m :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.gcd_pos_of_pos_left _ (by norm_num))
    have h2 : Nat.gcd 2 m * (m / Nat.gcd 2 m) = m := Nat.mul_div_cancel' hd
    exact Nat.eq_of_mul_eq_mul_right hpos (h.symm.trans h2.symm)
  refine ⟨neg_one_smul', hZ, hB', hH, ?_, ?_, ?_, conj_sr, ?_, ?_⟩
  · intro ho
    have : Nat.gcd 2 m = 1 := Nat.coprime_two_left.2 ho
    rw [this] at hH
    exact (Nat.card_eq_one_iff_unique.1 hH).1
  · intro he
    have : Nat.gcd 2 m = 2 := Nat.gcd_eq_left he.two_dvd
    rw [this] at hH
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨addEquivOfPrimeCardEq hH (Nat.card_zmod 2)⟩
  · have hf : Function.Bijective (fun i : ZMod m =>
        (⟨Subgroup.zpowers (sr i), i, rfl⟩ :
          {H : Subgroup (DihedralGroup m) // ∃ i, H = Subgroup.zpowers (sr i)})) := by
      constructor
      · intro i j h
        exact zpowers_sr_inj (congrArg Subtype.val h)
      · rintro ⟨H, i, rfl⟩
        exact ⟨i, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_zmod]
  · intro ho i j
    rw [conj_sr]
    have h2 : IsUnit ((2 : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 ho)
    obtain ⟨u, hu⟩ := h2
    push_cast at hu
    refine ⟨(↑u⁻¹ : ZMod m) * (j - i), ?_⟩
    rw [← hu, Units.mul_inv_cancel_left]
  · intro he
    constructor
    · rw [conj_sr]
      rintro ⟨k, hk⟩
      have h := congrArg (ZMod.castHom he.two_dvd (ZMod 2)) hk
      rw [sub_zero, map_one, map_mul, map_ofNat] at h
      have h0 : (2 : ZMod 2) = 0 := by decide
      rw [h0, zero_mul] at h
      exact one_ne_zero h
    · intro j
      rw [conj_sr, conj_sr]
      have hj : ((j.val : ℕ) : ZMod m) = j := ZMod.natCast_zmod_val j
      rcases Nat.even_or_odd' j.val with ⟨q, hq | hq⟩
      · left; refine ⟨q, ?_⟩; rw [sub_zero, ← hj, hq]; push_cast; ring
      · right; refine ⟨q, ?_⟩; rw [← hj, hq]; push_cast; ring

/-! ### Exercise 2 -/

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.02.solution` -/
theorem ex02 :
    (¬ ∀ (Q A : Type) [Group Q] [AddCommGroup A] [DistribMulAction Q A] (d : Q → A),
        (∀ x y, d (x * y) = d x + x • d y) → ∀ x : Q, d x⁻¹ = - d x) ∧
    (∃ d : ℤˣ → ZMod 3, (∀ a : ZMod 3, (-1 : ℤˣ) • a = -a) ∧
      (∀ x y, d (x * y) = d x + x • d y) ∧ d 1 = 0 ∧ d (-1) = 1 ∧
      (-1 : ℤˣ)⁻¹ = -1 ∧ d (-1)⁻¹ ≠ - d (-1) ∧ - d (-1) = 2) ∧
    (∀ (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] (d : Q → A),
      (∀ x y, d (x * y) = d x + x • d y) → ∀ x : Q,
        d x⁻¹ = -(x⁻¹ • d x) ∧ (x⁻¹ • d x = d x → d x⁻¹ = - d x)) := by
  have hex : ∃ d : ℤˣ → ZMod 3, (∀ a : ZMod 3, (-1 : ℤˣ) • a = -a) ∧
      (∀ x y, d (x * y) = d x + x • d y) ∧ d 1 = 0 ∧ d (-1) = 1 ∧
      (-1 : ℤˣ)⁻¹ = -1 ∧ d (-1)⁻¹ ≠ - d (-1) ∧ - d (-1) = 2 := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have hi : (-1 : ℤˣ)⁻¹ = -1 := by decide
    refine ⟨fun u => if u = 1 then 0 else 1, neg_one_smul', ?_, by simp, by simp [hne], hi, ?_, ?_⟩
    · intro x y
      rcases units_cases x with rfl | rfl <;> rcases units_cases y with rfl | rfl <;>
        simp [hne, neg_one_smul']
    · simp only [hi, ite_eq_right hne]; decide
    · simp only [ite_eq_right hne]; decide
  refine ⟨?_, hex, ?_⟩
  · intro h
    obtain ⟨d, _, hd, _, _, _, hn, _⟩ := hex
    exact hn (h ℤˣ (ZMod 3) d hd (-1))
  · intro Q A _ _ _ d hd x
    have h1 : d 1 = 0 := Z1_one (⟨d, hd⟩ : Z1 Q A)
    have h := hd x⁻¹ x
    rw [inv_mul_cancel, h1] at h
    have h2 : d x⁻¹ = -(x⁻¹ • d x) := eq_neg_of_add_eq_zero_left h.symm
    exact ⟨h2, fun hf => by rw [h2, hf]⟩

/-! ### Exercise 3 -/

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.03.solution` -/
theorem ex03 {Q A : Type*} [Group Q] [Fintype Q] [AddCommGroup A] [DistribMulAction Q A]
    (d : Q → A) (hd : ∀ x y, d (x * y) = d x + x • d y) (x : Q) :
    (∑ y, d (x * y) = ∑ y, d y) ∧
    Fintype.card Q • d x = (∑ y, d y) - x • ∑ y, d y := by
  have h4 : ∑ y, d (x * y) = ∑ y, d y := Equiv.sum_comp (Equiv.mulLeft x) d
  refine ⟨h4, ?_⟩
  have h2 : ∑ y, d (x * y) = Fintype.card Q • d x + x • ∑ y, d y := by
    simp only [hd x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.smul_sum]
  rw [h4] at h2
  exact eq_sub_of_add_eq h2.symm

/-! ### Exercise 4 -/

abbrev S4 := Equiv.Perm (Fin 4)

def IsV (σ : S4) : Prop := σ = 1 ∨ (σ * σ = 1 ∧ ∀ i, σ i ≠ i)

instance : DecidablePred IsV := fun σ => by unfold IsV; infer_instance

def V : Subgroup S4 where
  carrier := {σ | IsV σ}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have h : ∀ a b : S4, IsV a → IsV b → IsV (a * b) := by decide +kernel
    exact h a b ha hb
  inv_mem' {a} ha := by
    have h : ∀ a : S4, IsV a → IsV a⁻¹ := by decide
    exact h a ha

instance : DecidablePred (· ∈ V) := fun σ => inferInstanceAs (Decidable (IsV σ))

abbrev St (i : Fin 4) : Subgroup S4 := MulAction.stabilizer S4 i

instance (i : Fin 4) : DecidablePred (· ∈ St i) := fun σ =>
  decidable_of_iff (σ i = i) Iff.rfl

lemma cardV : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma cardSt (i : Fin 4) : Nat.card (St i) = 6 := by
  rw [Nat.card_eq_fintype_card]; revert i; decide

lemma cardS4 : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma disjV (i : Fin 4) : Disjoint V (St i) := by
  rw [Subgroup.disjoint_def]
  intro x hx hs
  rcases hx with h | h
  · exact h
  · exact absurd hs (h.2 i)

lemma compSt (i : Fin 4) : V.IsComplement' (St i) :=
  Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cardV, cardSt, cardS4]) (disjV i)

lemma Vnormal (g v : S4) (hv : v ∈ V) : g * v * g⁻¹ ∈ V := by
  have h : ∀ g v : S4, IsV v → IsV (g * v * g⁻¹) := by decide +kernel
  exact h g v hv

def s0 : S4 := Equiv.swap 0 1
def r0 : S4 := Equiv.swap 0 1 * Equiv.swap 1 2

lemma rel_mem (v w : S4) (hv : IsV v) (hw : IsV w) :
    IsV ((s0 * v) * (s0 * v)) ∧ IsV ((r0 * w) ^ 3) ∧
    IsV (((s0 * v) * (r0 * w)) * ((s0 * v) * (r0 * w))) := by
  revert v w; decide +kernel

lemma rel_key (v w : S4) (hv : IsV v) (hw : IsV w) :
    (s0 * v) * (s0 * v) = 1 → (r0 * w) ^ 3 = 1 →
    ((s0 * v) * (r0 * w)) * ((s0 * v) * (r0 * w)) = 1 →
    ∃ i, (s0 * v) i = i ∧ (r0 * w) i = i ∧ ∀ g : S4, g i = i →
      g = 1 ∨ g = s0 * v ∨ g = r0 * w ∨ g = (r0 * w) * (r0 * w) ∨
      g = (s0 * v) * (r0 * w) ∨ g = (s0 * v) * (r0 * w) * (r0 * w) := by
  revert v w; decide +kernel

lemma comp_eq_St (K : Subgroup S4) (hK : V.IsComplement' K) : ∃ i, K = St i := by
  have lift : ∀ s : S4, ∃ v ∈ V, s * v ∈ K := by
    intro s
    obtain ⟨⟨v, k⟩, h⟩ := hK.2 s
    change v.1 * k.1 = s at h
    refine ⟨s⁻¹ * v.1⁻¹ * s, ?_, ?_⟩
    · simpa using Vnormal s⁻¹ _ (V.inv_mem v.2)
    · have : s * (s⁻¹ * v.1⁻¹ * s) = k.1 := by rw [← h]; group
      rw [this]; exact k.2
  have triv : ∀ x, x ∈ V → x ∈ K → x = 1 := fun x h1 h2 =>
    Subgroup.disjoint_def.1 hK.disjoint h1 h2
  obtain ⟨v, hv, ha⟩ := lift s0
  obtain ⟨w, hw, hb⟩ := lift r0
  obtain ⟨m1, m2, m3⟩ := rel_mem v w hv hw
  obtain ⟨i, _, _, hg⟩ := rel_key v w hv hw
    (triv _ m1 (mul_mem ha ha)) (triv _ m2 (pow_mem hb 3))
    (triv _ m3 (mul_mem (mul_mem ha hb) (mul_mem ha hb)))
  have le : St i ≤ K := by
    intro g h
    rcases hg g h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ha
    · exact hb
    · exact mul_mem hb hb
    · exact mul_mem ha hb
    · exact mul_mem (mul_mem ha hb) hb
  have hc : Nat.card K = 6 := by
    have h := hK.card_mul_card
    rw [cardV, cardS4] at h
    omega
  exact ⟨i, (Subgroup.eq_of_le_of_card_ge le (by rw [hc, cardSt])).symm⟩

lemma St_inj : Function.Injective St := by
  intro i j h
  have key : ∀ i j : Fin 4, (∀ g : S4, g i = i → g j = j) → i = j := by decide +kernel
  exact key i j (fun g hg => by
    have : g ∈ St i := hg
    rw [h] at this; exact this)

lemma StS3 (i : Fin 4) : Nonempty (St i ≃* Equiv.Perm (Fin 3)) := by
  let f : Equiv.Perm {a : Fin 4 // a ≠ i} →* S4 := Equiv.Perm.ofSubtype
  have hf : Function.Injective f := Equiv.Perm.ofSubtype_injective
  have hc : Fintype.card {a : Fin 4 // a ≠ i} = 3 := by
    revert i; decide
  have le : f.range ≤ St i := by
    rintro _ ⟨σ, rfl⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)
  have eq : f.range = St i := by
    apply Subgroup.eq_of_le_of_card_ge le
    rw [cardSt, ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, hc]
    decide
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨((MulEquiv.subgroupCongr eq.symm).trans (MonoidHom.ofInjective hf).symm).trans
    e.permCongrHom⟩

lemma conjSt (i j : Fin 4) (g : S4) (h : g i = j) :
    (St i).map (MulAut.conj g).toMonoidHom = St j := by
  have := MulAction.stabilizer_smul_eq_stabilizer_map_conj g i
  rw [show g • i = j from h] at this
  exact this.symm

abbrev A4 : Subgroup S4 := alternatingGroup (Fin 4)

lemma V_le : V ≤ A4 := by
  intro v hv
  have h : ∀ v : S4, IsV v → Equiv.Perm.sign v = 1 := by decide +kernel
  exact h v hv

lemma cardA4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

abbrev W : Subgroup A4 := V.subgroupOf A4
abbrev T (i : Fin 4) : Subgroup A4 := (St i).subgroupOf A4

lemma cardW : Nat.card W = 4 := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe V_le).toEquiv, cardV]

lemma cardT (i : Fin 4) : Nat.card (T i) = 3 := by
  have h : ∀ i : Fin 4, Fintype.card {g : S4 // Equiv.Perm.sign g = 1 ∧ g i = i} = 3 := by
    decide +kernel
  have e : T i ≃ {g : S4 // Equiv.Perm.sign g = 1 ∧ g i = i} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun g : S4 => g ∈ A4) (fun g => g i = i)).trans
      (Equiv.subtypeEquivRight (fun g => by rw [Equiv.Perm.mem_alternatingGroup]))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, h]

lemma compT (i : Fin 4) : W.IsComplement' (T i) := by
  apply Subgroup.isComplement'_of_card_mul_and_disjoint
  · rw [cardW, cardT, cardA4]
  · rw [Subgroup.disjoint_def]
    intro x hx hs
    exact Subtype.ext (Subgroup.disjoint_def.1 (disjV i) hx hs)

lemma three_key : ∀ g : S4, g ^ 3 = 1 → g ≠ 1 → ∃ i, g i = i ∧
    ∀ h : S4, Equiv.Perm.sign h = 1 → h i = i → h = 1 ∨ h = g ∨ h = g * g := by
  decide +kernel

lemma comp_eq_T (K : Subgroup A4) (hK : W.IsComplement' K) : ∃ i, K = T i := by
  have hc : Nat.card K = 3 := by
    have h := hK.card_mul_card
    rw [cardW, cardA4] at h
    omega
  have hne : K ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at hc; omega
  obtain ⟨⟨g, hg⟩, h1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  have h1 : g ≠ 1 := fun e => h1' (Subtype.ext e)
  have h3 : g ^ 3 = 1 := by
    have := pow_card_eq_one' (G := K) (x := ⟨g, hg⟩)
    rw [hc] at this
    exact congrArg Subtype.val this
  obtain ⟨i, _, hi⟩ := three_key g.1 (congrArg Subtype.val h3) (fun e => h1 (Subtype.ext e))
  have le : T i ≤ K := by
    intro x hx
    rcases hi x.1 (Equiv.Perm.mem_alternatingGroup.1 x.2) hx with h | h | h
    · have : x = 1 := Subtype.ext h
      rw [this]; exact one_mem _
    · have : x = g := Subtype.ext h
      rw [this]; exact hg
    · have : x = g * g := Subtype.ext h
      rw [this]; exact mul_mem hg hg
  exact ⟨i, (Subgroup.eq_of_le_of_card_ge le (by rw [hc, cardT])).symm⟩

lemma conjT (i j : Fin 4) : ∃ g : A4, (T i).map (MulAut.conj g).toMonoidHom = T j := by
  have key : ∀ i j : Fin 4, ∃ g : S4, Equiv.Perm.sign g = 1 ∧ g i = j := by decide +kernel
  obtain ⟨g, hg, hij⟩ := key i j
  refine ⟨⟨g, Equiv.Perm.mem_alternatingGroup.2 hg⟩, ?_⟩
  ext x
  rw [Subgroup.mem_map_equiv]
  show (g⁻¹ * x.1 * g) i = i ↔ x.1 j = j
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hij, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq, hij]

/-- Derivations from `St 3` into `V`, the action being conjugation. -/
def Der (d : St 3 → S4) : Prop :=
  (∀ x, d x ∈ V) ∧ ∀ x y : St 3, d (x * y) = d x * (x.1 * d y * x.1⁻¹)

def prin (v : S4) : St 3 → S4 := fun x => v * (x.1 * v⁻¹ * x.1⁻¹)

lemma prin_der (v : S4) (hv : v ∈ V) : Der (prin v) := by
  refine ⟨fun x => mul_mem hv (Vnormal _ _ (V.inv_mem hv)), fun x y => ?_⟩
  simp only [prin, Subgroup.coe_mul]; group

lemma der_prin (d : St 3 → S4) (hd : Der d) : ∃ v ∈ V, d = prin v := by
  have hmul : ∀ x y : St 3, d (x * y) * (x * y).1 = (d x * x.1) * (d y * y.1) := by
    intro x y; rw [hd.2 x y, Subgroup.coe_mul]; group
  let f : St 3 →* S4 := MonoidHom.mk' (fun x => d x * x.1) hmul
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    change d x * x.1 = 1 at hx
    have : x.1 ∈ V := by
      have e : x.1 = (d x)⁻¹ := eq_inv_of_mul_eq_one_right hx
      rw [e]; exact V.inv_mem (hd.1 x)
    exact Subtype.ext (Subgroup.disjoint_def.1 (disjV 3) this x.2)
  have hc : Nat.card f.range = 6 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective finj).toEquiv, cardSt]
  have comp : V.IsComplement' f.range := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cardV, hc, cardS4])
    rw [Subgroup.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    change d y * y.1 ∈ V at hx
    have : y.1 ∈ V := by
      have := mul_mem (V.inv_mem (hd.1 y)) hx
      rwa [inv_mul_cancel_left] at this
    have hy : y = 1 := Subtype.ext (Subgroup.disjoint_def.1 (disjV 3) this y.2)
    rw [hy, map_one]
  obtain ⟨i, hi⟩ := comp_eq_St _ comp
  have trans : ∀ i : Fin 4, ∃ v : S4, IsV v ∧ v 3 = i := by decide +kernel
  obtain ⟨v, hv, h3⟩ := trans i
  refine ⟨v, hv, funext fun x => ?_⟩
  have hx : d x * x.1 ∈ St i := hi ▸ (show f x ∈ f.range from ⟨x, rfl⟩)
  rw [← conjSt 3 i v h3, Subgroup.mem_map] at hx
  obtain ⟨y, hy, e⟩ := hx
  change v * y * v⁻¹ = d x * x.1 at e
  have hyx : y * x.1⁻¹ = 1 := by
    apply Subgroup.disjoint_def.1 (disjV 3)
    · have h2 : y * x.1⁻¹ = (y * v * y⁻¹) * (v⁻¹ * d x) := by
        have : d x = v * y * v⁻¹ * x.1⁻¹ := by rw [e]; group
        rw [this]; group
      rw [h2]
      exact mul_mem (Vnormal _ _ hv) (mul_mem (V.inv_mem hv) (hd.1 x))
    · exact mul_mem hy (inv_mem x.2)
  have : y = x.1 := mul_inv_eq_one.1 hyx
  have e' : d x = v * x.1 * v⁻¹ * x.1⁻¹ := by rw [← this, e, this]; group
  rw [e']; simp only [prin]; group

lemma cardDer : Nat.card {d : St 3 → S4 // Der d} = 4 := by
  have hb : Function.Bijective (fun v : V => (⟨prin v.1, prin_der _ v.2⟩ :
      {d : St 3 → S4 // Der d})) := by
    constructor
    · intro v w h
      have h' := congrArg Subtype.val h
      have key : ∀ v w : S4, IsV v → IsV w →
          (∀ x : S4, x 3 = 3 → v * (x * v⁻¹ * x⁻¹) = w * (x * w⁻¹ * x⁻¹)) → v = w := by
        decide +kernel
      exact Subtype.ext (key v.1 w.1 v.2 w.2 (fun x hx => congrFun h' ⟨x, hx⟩))
    · rintro ⟨d, hd⟩
      obtain ⟨v, hv, rfl⟩ := der_prin d hd
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), cardV]

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.04.solution` -/
theorem ex04 :
    Nat.card V = 4 ∧
    (∀ σ : S4, σ ∈ V ↔ σ = 1 ∨ (σ * σ = 1 ∧ ∀ i, σ i ≠ i)) ∧
    (∀ K : Subgroup S4, V.IsComplement' K ↔ ∃ i, K = St i) ∧
    Function.Injective St ∧
    (∀ i, Nonempty (St i ≃* Equiv.Perm (Fin 3))) ∧
    (∀ i j, ∃ g : S4, (St i).map (MulAut.conj g).toMonoidHom = St j) ∧
    (∀ K : Subgroup A4, W.IsComplement' K ↔ ∃ i, K = T i) ∧
    Function.Injective T ∧
    (∀ i, Nat.card (T i) = 3) ∧
    (∀ i j, ∃ g : A4, (T i).map (MulAut.conj g).toMonoidHom = T j) ∧
    Nat.card {d : St 3 → S4 // Der d} = 4 ∧
    (∀ d, Der d → ∃ v ∈ V, d = prin v) := by
  refine ⟨cardV, fun _ => Iff.rfl, ?_, St_inj, StS3, ?_, ?_, ?_, cardT, conjT, cardDer, der_prin⟩
  · exact fun K => ⟨comp_eq_St K, fun ⟨i, h⟩ => h ▸ compSt i⟩
  · intro i j
    exact ⟨Equiv.swap i j, conjSt i j _ (Equiv.swap_apply_left i j)⟩
  · exact fun K => ⟨comp_eq_T K, fun ⟨i, h⟩ => h ▸ compT i⟩
  · intro i j h
    have key : ∀ i j : Fin 4, (∀ g : S4, Equiv.Perm.sign g = 1 → g i = i → g j = j) → i = j := by
      decide +kernel
    exact key i j (fun g hs hg => by
      have : (⟨g, Equiv.Perm.mem_alternatingGroup.2 hs⟩ : A4) ∈ T i := hg
      rw [h] at this; exact this)

/-! ### Exercise 5 -/

section Twelve

variable {G : Type*} [Group G] [Finite G]

lemma twelve (hG : Nat.card G = 12) (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3) :
    (∀ B : Subgroup G, Nat.card B = 3 → B = A) ∧
    (∀ K : Subgroup G, A.IsComplement' K ↔ Nat.card K = 4) ∧
    (∀ K K' : Subgroup G, A.IsComplement' K → A.IsComplement' K' →
      ∃ g : G, K.map (MulAut.conj g).toMonoidHom = K') ∧
    (∃ K : Subgroup G, Nat.card K = 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f3 : (Nat.card G).factorization 3 = 1 := by
    rw [hG, show 12 = 3 ^ 1 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
    simp
  have f2 : (Nat.card G).factorization 2 = 2 := by
    rw [hG, show 12 = 2 ^ 2 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    simp
  have comp : ∀ K : Subgroup G, A.IsComplement' K ↔ Nat.card K = 4 := by
    intro K
    constructor
    · intro h
      have := h.card_mul_card
      rw [hA, hG] at this
      omega
    · intro h
      apply Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hA, h, hG])
      exact Subgroup.disjoint_of_coprime_natCard (by rw [hA, h]; decide)
  have c2 : ∀ K : Subgroup G, Nat.card K = 4 → Nat.card K = 2 ^ (Nat.card G).factorization 2 := by
    intro K h; rw [f2, h]; norm_num
  refine ⟨?_, comp, ?_, ?_⟩
  · intro B hB
    have c3 : ∀ K : Subgroup G, Nat.card K = 3 → Nat.card K = 3 ^ (Nat.card G).factorization 3 := by
      intro K h; rw [f3, h]; norm_num
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard A (c3 A hA))
      (Sylow.ofCard B (c3 B hB))
    have h := congrArg (fun P : Sylow 3 G => (P : Subgroup G)) hg
    simp only [Sylow.coe_subgroup_smul, Sylow.coe_ofCard] at h
    rw [Subgroup.Normal.conj_smul_eq_self] at h
    exact h.symm
  · intro K K' hK hK'
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard K (c2 K ((comp K).1 hK)))
      (Sylow.ofCard K' (c2 K' ((comp K').1 hK')))
    have h := congrArg (fun P : Sylow 2 G => (P : Subgroup G)) hg
    simp only [Sylow.coe_subgroup_smul, Sylow.coe_ofCard] at h
    exact ⟨g, h⟩
  · have P : Sylow 2 G := default
    refine ⟨P, ?_⟩
    rw [P.card_eq_multiplicity, f2]; norm_num

lemma ncard_one (hG : Nat.card G = 12) (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3)
    (S : Finset G) (hS : S.card = 4) (h4 : ∀ x : G, x ^ 4 = 1 → x ∈ S) :
    {K : Subgroup G | A.IsComplement' K}.ncard = 1 := by
  obtain ⟨_, comp, _, K0, h0⟩ := twelve hG A hA
  have key : ∀ K : Subgroup G, Nat.card K = 4 → (K : Set G) = S := by
    intro K hK
    apply Set.eq_of_subset_of_ncard_le _ _ S.finite_toSet
    · intro x hx
      have := pow_card_eq_one' (G := K) (x := ⟨x, hx⟩)
      rw [hK] at this
      exact h4 x (congrArg Subtype.val this)
    · rw [Set.ncard_coe_finset, hS, ← Nat.card_coe_set_eq]
      exact hK.ge
  rw [Set.ncard_eq_one]
  refine ⟨K0, Set.eq_singleton_iff_unique_mem.2 ⟨(comp K0).2 h0, fun K hK => ?_⟩⟩
  exact SetLike.coe_injective ((key K ((comp K).1 hK)).trans (key K0 h0).symm)

lemma mem_zp3 {g : G} (h3 : g ^ 3 = 1) (x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g ∨ x = g * g := by
  constructor
  · rintro ⟨k, rfl⟩
    have h : g ^ (3 : ℤ) = 1 := by exact_mod_cast h3
    have : g ^ k = g ^ (k % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
      rw [zpow_add, zpow_mul, h, one_zpow, mul_one]
    change g ^ k = 1 ∨ g ^ k = g ∨ g ^ k = g * g
    rw [this]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h]
    · left; simp
    · right; left; simp
    · right; right; rw [zpow_two]
  · rintro (rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)

lemma card_zp3 {g : G} (h3 : g ^ 3 = 1) (h1 : g ≠ 1) : Nat.card (Subgroup.zpowers g) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_zpowers, orderOf_eq_prime h3 h1]

lemma normal_zp3 {g : G} (h3 : g ^ 3 = 1) (h : ∀ x : G, x * g * x⁻¹ = g ∨ x * g * x⁻¹ = g * g) :
    (Subgroup.zpowers g).Normal := by
  constructor
  intro n hn x
  have hg : x * g * x⁻¹ ∈ Subgroup.zpowers g := by
    rcases h x with e | e <;> rw [e]
    · exact Subgroup.mem_zpowers _
    · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  rcases (mem_zp3 h3 n).1 hn with e | e | e <;> rw [e]
  · simp
  · exact hg
  · rw [← conj_mul]
    exact mul_mem hg hg

end Twelve

open DihedralGroup in
def KD (i : ZMod 6) : Subgroup (DihedralGroup 6) where
  carrier := {x | x = 1 ∨ x = r 3 ∨ x = sr i ∨ x = sr (i + 3)}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have h : ∀ i : ZMod 6, ∀ a b : DihedralGroup 6,
        (a = 1 ∨ a = r 3 ∨ a = sr i ∨ a = sr (i + 3)) →
        (b = 1 ∨ b = r 3 ∨ b = sr i ∨ b = sr (i + 3)) →
        (a * b = 1 ∨ a * b = r 3 ∨ a * b = sr i ∨ a * b = sr (i + 3)) := by decide +kernel
    exact h i a b ha hb
  inv_mem' {a} ha := by
    have h : ∀ i : ZMod 6, ∀ a : DihedralGroup 6,
        (a = 1 ∨ a = r 3 ∨ a = sr i ∨ a = sr (i + 3)) →
        (a⁻¹ = 1 ∨ a⁻¹ = r 3 ∨ a⁻¹ = sr i ∨ a⁻¹ = sr (i + 3)) := by decide +kernel
    exact h i a ha

open QuaternionGroup in
def KQ (i : ZMod 6) : Subgroup (QuaternionGroup 3) where
  carrier := {x | x = 1 ∨ x = a 3 ∨ x = xa i ∨ x = xa (i + 3)}
  one_mem' := Or.inl rfl
  mul_mem' {b c} hb hc := by
    have h : ∀ i : ZMod 6, ∀ b c : QuaternionGroup 3,
        (b = 1 ∨ b = a 3 ∨ b = xa i ∨ b = xa (i + 3)) →
        (c = 1 ∨ c = a 3 ∨ c = xa i ∨ c = xa (i + 3)) →
        (b * c = 1 ∨ b * c = a 3 ∨ b * c = xa i ∨ b * c = xa (i + 3)) := by
      set_option maxRecDepth 20000 in decide +kernel
    exact h i b c hb hc
  inv_mem' {b} hb := by
    have h : ∀ i : ZMod 6, ∀ b : QuaternionGroup 3,
        (b = 1 ∨ b = a 3 ∨ b = xa i ∨ b = xa (i + 3)) →
        (b⁻¹ = 1 ∨ b⁻¹ = a 3 ∨ b⁻¹ = xa i ∨ b⁻¹ = xa (i + 3)) := by
      set_option maxRecDepth 20000 in decide +kernel
    exact h i b hb

instance (i : ZMod 6) : DecidablePred (· ∈ KD i) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = DihedralGroup.r 3 ∨ x = DihedralGroup.sr i ∨
    x = DihedralGroup.sr (i + 3)))

instance (i : ZMod 6) : DecidablePred (· ∈ KQ i) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = QuaternionGroup.a 3 ∨ x = QuaternionGroup.xa i ∨
    x = QuaternionGroup.xa (i + 3)))

/-- A family of three subgroups of order four that catches every subgroup of order four. -/
lemma three_count {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12) (A : Subgroup G)
    [A.Normal] (hA : Nat.card A = 3) (F : Fin 3 → Subgroup G) (hF : ∀ i, Nat.card (F i) = 4)
    (hinj : Function.Injective F) (hsur : ∀ K : Subgroup G, Nat.card K = 4 → ∃ i, K = F i) :
    (∀ K, A.IsComplement' K ↔ ∃ i, K = F i) ∧
    {K : Subgroup G | A.IsComplement' K}.ncard = 3 := by
  obtain ⟨_, comp, _, _⟩ := twelve hG A hA
  have h : ∀ K, A.IsComplement' K ↔ ∃ i, K = F i := fun K =>
    ⟨fun h => hsur K ((comp K).1 h), fun ⟨i, e⟩ => (comp K).2 (e ▸ hF i)⟩
  refine ⟨h, ?_⟩
  have : {K : Subgroup G | A.IsComplement' K} = Set.range F := by
    ext K
    simp only [Set.mem_setOf_eq, h K, Set.mem_range, eq_comm]
  rw [this, Set.ncard_range_of_injective hinj, Nat.card_fin]

open DihedralGroup in
lemma D6_part : ∃ A : Subgroup (DihedralGroup 6), A = Subgroup.zpowers (r 2) ∧ A.Normal ∧
    Nat.card A = 3 ∧
    (∀ K, A.IsComplement' K ↔ ∃ i : Fin 3, K = KD (i.val : ZMod 6)) ∧
    {K : Subgroup (DihedralGroup 6) | A.IsComplement' K}.ncard = 3 := by
  have h3 : (r 2 : DihedralGroup 6) ^ 3 = 1 := by decide
  have h1 : (r 2 : DihedralGroup 6) ≠ 1 := by decide
  have hn := normal_zp3 h3 (by decide +kernel)
  have hc := card_zp3 h3 h1
  have hG : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have cK : ∀ i : ZMod 6, Nat.card (KD i) = 4 := by
    intro i; rw [Nat.card_eq_fintype_card]; revert i; decide +kernel
  have per : ∀ i : ZMod 6, ∃ j : Fin 3, KD i = KD (j.val : ZMod 6) := by
    intro i
    have h : ∀ i : ZMod 6, ∃ j : Fin 3, ∀ x, x ∈ KD i ↔ x ∈ KD (j.val : ZMod 6) := by
      decide +kernel
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, Subgroup.ext hj⟩
  obtain ⟨hcomp, hcount⟩ := three_count hG _ hc (fun i : Fin 3 => KD (i.val : ZMod 6))
    (fun i => cK _) (by
      intro i j h
      have key : ∀ i j : Fin 3, (sr (i.val : ZMod 6) : DihedralGroup 6) ∈ KD (j.val : ZMod 6)
          → i = j := by decide +kernel
      refine key i j ?_
      change KD (i.val : ZMod 6) = KD (j.val : ZMod 6) at h
      rw [← h]; exact Or.inr (Or.inr (Or.inl rfl))) (by
      intro K hK
      have pow : ∀ x ∈ K, x ^ 4 = 1 := by
        intro x hx
        have := pow_card_eq_one' (G := K) (x := ⟨x, hx⟩)
        rw [hK] at this
        exact congrArg Subtype.val this
      have hsr : ∃ i : ZMod 6, sr i ∈ K := by
        by_contra hno
        have sub : (K : Set (DihedralGroup 6)) ⊆ {1, r 3} := by
          intro x hx
          have key : ∀ x : DihedralGroup 6, x ^ 4 = 1 → (x = 1 ∨ x = r 3) ∨ ∃ i, x = sr i := by
            decide +kernel
          rcases key x (pow x hx) with h | ⟨i, rfl⟩
          · exact h
          · exact absurd ⟨i, hx⟩ hno
        have h4 : (K : Set (DihedralGroup 6)).ncard = 4 := by
          rw [← Nat.card_coe_set_eq]; exact hK
        have := Set.ncard_le_ncard sub
        rw [h4, Set.ncard_pair (by decide)] at this
        omega
      obtain ⟨i, hi⟩ := hsr
      have le : K ≤ KD i := by
        intro x hx
        have key : ∀ i : ZMod 6, ∀ x : DihedralGroup 6, x ^ 4 = 1 → (x * sr i) ^ 4 = 1 →
            x ∈ KD i := by decide +kernel
        exact key i x (pow x hx) (pow _ (mul_mem hx hi))
      obtain ⟨j, hj⟩ := per i
      exact ⟨j, (Subgroup.eq_of_le_of_card_ge le (by rw [hK, cK])).trans hj⟩)
  exact ⟨_, rfl, hn, hc, hcomp, hcount⟩

open QuaternionGroup in
lemma Q_part : ∃ A : Subgroup (QuaternionGroup 3), A = Subgroup.zpowers (a 2) ∧ A.Normal ∧
    Nat.card A = 3 ∧
    (∀ K, A.IsComplement' K ↔ ∃ i : Fin 3, K = KQ (i.val : ZMod 6)) ∧
    {K : Subgroup (QuaternionGroup 3) | A.IsComplement' K}.ncard = 3 := by
  have h3 : (a 2 : QuaternionGroup 3) ^ 3 = 1 := by decide +kernel
  have h1 : (a 2 : QuaternionGroup 3) ≠ 1 := by decide
  have hn := normal_zp3 h3 (by set_option maxRecDepth 20000 in decide +kernel)
  have hc := card_zp3 h3 h1
  have hG : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have cK : ∀ i : ZMod 6, Nat.card (KQ i) = 4 := by
    intro i; rw [Nat.card_eq_fintype_card]; revert i
    set_option maxRecDepth 20000 in decide +kernel
  have per : ∀ i : ZMod 6, ∃ j : Fin 3, KQ i = KQ (j.val : ZMod 6) := by
    intro i
    have h : ∀ i : ZMod 6, ∃ j : Fin 3, ∀ x, x ∈ KQ i ↔ x ∈ KQ (j.val : ZMod 6) := by
      set_option maxRecDepth 20000 in decide +kernel
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, Subgroup.ext hj⟩
  obtain ⟨hcomp, hcount⟩ := three_count hG _ hc (fun i : Fin 3 => KQ (i.val : ZMod 6))
    (fun i => cK _) (by
      intro i j h
      have key : ∀ i j : Fin 3, (xa (i.val : ZMod 6) : QuaternionGroup 3) ∈ KQ (j.val : ZMod 6)
          → i = j := by set_option maxRecDepth 20000 in decide +kernel
      refine key i j ?_
      change KQ (i.val : ZMod 6) = KQ (j.val : ZMod 6) at h
      rw [← h]; exact Or.inr (Or.inr (Or.inl rfl))) (by
      intro K hK
      have pow : ∀ x ∈ K, x ^ 4 = 1 := by
        intro x hx
        have := pow_card_eq_one' (G := K) (x := ⟨x, hx⟩)
        rw [hK] at this
        exact congrArg Subtype.val this
      have hsr : ∃ i : ZMod 6, xa i ∈ K := by
        by_contra hno
        have sub : (K : Set (QuaternionGroup 3)) ⊆ {1, a 3} := by
          intro x hx
          have key : ∀ x : QuaternionGroup 3, x ^ 4 = 1 → (x = 1 ∨ x = a 3) ∨ ∃ i, x = xa i := by
            set_option maxRecDepth 20000 in decide +kernel
          rcases key x (pow x hx) with h | ⟨i, rfl⟩
          · exact h
          · exact absurd ⟨i, hx⟩ hno
        have h4 : (K : Set (QuaternionGroup 3)).ncard = 4 := by
          rw [← Nat.card_coe_set_eq]; exact hK
        have := Set.ncard_le_ncard sub
        rw [h4, Set.ncard_pair (by decide)] at this
        omega
      obtain ⟨i, hi⟩ := hsr
      have le : K ≤ KQ i := by
        intro x hx
        have key : ∀ i : ZMod 6, ∀ x : QuaternionGroup 3, x ^ 4 = 1 → (x * xa i) ^ 4 = 1 →
            x ∈ KQ i := by set_option maxRecDepth 20000 in decide +kernel
        exact key i x (pow x hx) (pow _ (mul_mem hx hi))
      obtain ⟨j, hj⟩ := per i
      exact ⟨j, (Subgroup.eq_of_le_of_card_ge le (by rw [hK, cK])).trans hj⟩)
  exact ⟨_, rfl, hn, hc, hcomp, hcount⟩

/-- The answer for one group of order 12: `A` is its only subgroup of order 3, it has `n`
complements, and they form one conjugacy class. -/
def Answer {G : Type*} [Group G] (A : Subgroup G) (n : ℕ) : Prop :=
  A.Normal ∧ Nat.card A = 3 ∧ (∀ B : Subgroup G, Nat.card B = 3 → B = A) ∧
  {K : Subgroup G | A.IsComplement' K}.ncard = n ∧
  (∀ K K' : Subgroup G, A.IsComplement' K → A.IsComplement' K' →
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = K')

lemma mkAnswer {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12) (A : Subgroup G)
    [hn : A.Normal] (hA : Nat.card A = 3) {n : ℕ}
    (h : {K : Subgroup G | A.IsComplement' K}.ncard = n) : Answer A n := by
  obtain ⟨u, _, c, _⟩ := twelve hG A hA
  exact ⟨hn, hA, u, h, c⟩

open DihedralGroup QuaternionGroup Multiplicative in
/-- `x.grp.extensions.derivations-and-schur-zassenhaus.05.solution` -/
theorem ex05 :
    Answer (Subgroup.zpowers (ofAdd (4 : ZMod 12))) 1 ∧
    Answer (Subgroup.zpowers (ofAdd ((2, 0) : ZMod 6 × ZMod 2))) 1 ∧
    Answer (Subgroup.zpowers (r 2 : DihedralGroup 6)) 3 ∧
    Answer (Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 3)) 3 ∧
    (∀ K : Subgroup (DihedralGroup 6), (Subgroup.zpowers (r 2 : DihedralGroup 6)).IsComplement' K →
      Nat.card K = 4 ∧ (∀ x ∈ K, x * x = 1) ∧
      ∃ i : ZMod 6, ∀ x, x ∈ K ↔ x = 1 ∨ x = r 3 ∨ x = sr i ∨ x = sr (i + 3)) ∧
    (∀ K : Subgroup (QuaternionGroup 3),
      (Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 3)).IsComplement' K ↔
      (K = Subgroup.zpowers (xa 0) ∨ K = Subgroup.zpowers (xa 1) ∨
        K = Subgroup.zpowers (xa 2))) ∧
    (orderOf (xa 0 : QuaternionGroup 3) = 4 ∧ orderOf (xa 1 : QuaternionGroup 3) = 4 ∧
      orderOf (xa 2 : QuaternionGroup 3) = 4) ∧
    ((QuaternionGroup.a 2 : QuaternionGroup 3) ^ 3 = 1 ∧ (xa 0 : QuaternionGroup 3) ^ 4 = 1 ∧
      (xa 0 : QuaternionGroup 3) * QuaternionGroup.a 2 * (xa 0)⁻¹ = (QuaternionGroup.a 2)⁻¹ ∧
      Subgroup.closure {(QuaternionGroup.a 2 : QuaternionGroup 3), xa 0} = ⊤) := by
  have hD : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have hQ : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have ord : ∀ i : ZMod 6, orderOf (xa i : QuaternionGroup 3) = 4 := fun i =>
    QuaternionGroup.orderOf_xa (n := 3) i
  have zpQ : ∀ i : Fin 3, KQ (i.val : ZMod 6) = Subgroup.zpowers (xa (i.val : ZMod 6)) := by
    intro i
    symm
    have cK : Nat.card (KQ (i.val : ZMod 6)) = 4 := by
      rw [Nat.card_eq_fintype_card]; revert i
      set_option maxRecDepth 20000 in decide +kernel
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [cK, Nat.card_zpowers, ord]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨ord 0, ord 1, ord 2⟩, ?_, ?_, ?_, ?_⟩
  · have h3 : (ofAdd (4 : ZMod 12)) ^ 3 = 1 := by decide
    have hc := card_zp3 h3 (by decide)
    have hG : Nat.card (Multiplicative (ZMod 12)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    exact mkAnswer hG _ hc (ncard_one hG _ hc
      (Finset.univ.filter (fun x => x ^ 4 = 1)) (by decide +kernel)
      (fun x hx => by simpa using hx))
  · have h3 : (ofAdd ((2, 0) : ZMod 6 × ZMod 2)) ^ 3 = 1 := by decide
    have hc := card_zp3 h3 (by decide)
    have hG : Nat.card (Multiplicative (ZMod 6 × ZMod 2)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    exact mkAnswer hG _ hc (ncard_one hG _ hc
      (Finset.univ.filter (fun x => x ^ 4 = 1)) (by decide +kernel)
      (fun x hx => by simpa using hx))
  · obtain ⟨_, rfl, hn, hc, _, hcount⟩ := D6_part
    exact mkAnswer hD _ hc hcount
  · obtain ⟨_, rfl, hn, hc, _, hcount⟩ := Q_part
    exact mkAnswer hQ _ hc hcount
  · intro K hK
    obtain ⟨_, rfl, _, hc, hcomp, _⟩ := D6_part
    obtain ⟨i, rfl⟩ := (hcomp K).1 hK
    refine ⟨?_, ?_, i.val, fun _ => Iff.rfl⟩
    · have h := hK.card_mul_card
      rw [hc, hD] at h
      omega
    · have key : ∀ i : ZMod 6, ∀ x : DihedralGroup 6, x ∈ KD i → x * x = 1 := by decide +kernel
      exact key _
  · intro K
    obtain ⟨_, rfl, _, _, hcomp, _⟩ := Q_part
    rw [hcomp]
    constructor
    · rintro ⟨i, rfl⟩
      rw [zpQ]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, (zpQ 0).symm⟩
      · exact ⟨1, (zpQ 1).symm⟩
      · exact ⟨2, (zpQ 2).symm⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [eq_top_iff]
    rintro x -
    have ha : (QuaternionGroup.a 2 : QuaternionGroup 3) ∈
        Subgroup.closure {(QuaternionGroup.a 2 : QuaternionGroup 3), xa 0} :=
      Subgroup.subset_closure (Or.inl rfl)
    have hx : (xa 0 : QuaternionGroup 3) ∈
        Subgroup.closure {(QuaternionGroup.a 2 : QuaternionGroup 3), xa 0} :=
      Subgroup.subset_closure (Or.inr rfl)
    have key : ∀ x : QuaternionGroup 3, ∃ i j : Fin 4,
        x = (QuaternionGroup.a 2) ^ i.val * (xa 0) ^ j.val := by
      set_option maxRecDepth 20000 in decide +kernel
    obtain ⟨i, j, rfl⟩ := key x
    exact mul_mem (pow_mem ha _) (pow_mem hx _)

/-! ### Exercise 6 -/

open Multiplicative in
/-- `x.grp.extensions.derivations-and-schur-zassenhaus.06.solution` -/
theorem ex06 (p : ℕ) [Fact p.Prime]
    (A : Subgroup (Multiplicative (ZMod p × ZMod p))) (hA : Nat.card A = p) :
    {K : Subgroup (Multiplicative (ZMod p × ZMod p)) | A.IsComplement' K}.ncard = p ∧
    (∀ K K', A.IsComplement' K → A.IsComplement' K' → K ≠ K' →
      ∀ g, K.map (MulAut.conj g).toMonoidHom ≠ K') := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set G := Multiplicative (ZMod p × ZMod p)
  have hG : Nat.card G = p * p := by
    rw [show Nat.card G = Nat.card (ZMod p × ZMod p) from rfl, Nat.card_prod, Nat.card_zmod]
  have powp : ∀ g : G, g ^ p = 1 := by
    intro g
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext <;> simp
  have card_zp : ∀ g : G, g ≠ 1 → Nat.card (Subgroup.zpowers g) = p := by
    intro g h
    rw [Nat.card_zpowers, orderOf_eq_prime (powp g) h]
  let f : Option (ZMod p) → Subgroup G := fun o =>
    Subgroup.zpowers (ofAdd (o.elim (0, 1) (fun k => (1, k))))
  have ne1 : ∀ o : Option (ZMod p), (ofAdd (o.elim (0, 1) (fun k => (1, k))) : G) ≠ 1 := by
    intro o h
    have h' := congrArg toAdd h
    cases o with
    | none => exact one_ne_zero (congrArg Prod.snd h')
    | some k => exact one_ne_zero (congrArg Prod.fst h')
  have cf : ∀ o, Nat.card (f o) = p := fun o => card_zp _ (ne1 o)
  have mem : ∀ (u v : ZMod p × ZMod p), (ofAdd v : G) ∈ Subgroup.zpowers (ofAdd u) →
      ∃ n : ℤ, n • u = v := by
    rintro u v ⟨n, h⟩
    exact ⟨n, congrArg toAdd h⟩
  have finj : Function.Injective f := by
    intro o o' h
    have m : (ofAdd (o'.elim (0, 1) (fun k => (1, k))) : G) ∈ f o := by
      rw [h]; exact Subgroup.mem_zpowers _
    obtain ⟨n, hn⟩ := mem _ _ m
    have h1 := congrArg Prod.fst hn
    have h2 := congrArg Prod.snd hn
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some k => simp at h1
    | some k =>
      cases o' with
      | none =>
        simp only [Option.elim_some, Option.elim_none, zsmul_eq_mul, Prod.fst_mul,
          Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, mul_one] at h1 h2
        rw [h1, zero_mul] at h2
        exact absurd h2.symm one_ne_zero
      | some k' =>
        simp only [Option.elim_some, zsmul_eq_mul, Prod.fst_mul, Prod.snd_mul,
          Prod.fst_intCast, Prod.snd_intCast, mul_one] at h1 h2
        rw [h1, one_mul] at h2
        rw [h2]
  have eqf : ∀ (g : G) (o : Option (ZMod p)) (n : ℕ), g ≠ 1 →
      (ofAdd (o.elim (0, 1) (fun k => (1, k))) : G) ^ n = g → Subgroup.zpowers g = f o := by
    intro g o n hg h
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le, ← h]
      exact pow_mem (Subgroup.mem_zpowers _) _
    · rw [cf, card_zp g hg]
  have fsurj : ∀ K : Subgroup G, Nat.card K = p → ∃ o, f o = K := by
    intro K hK
    have hne : K ≠ ⊥ := by
      intro h; rw [h, Subgroup.card_bot] at hK; exact hp.one_lt.ne hK
    obtain ⟨⟨g, hg⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    have g1 : g ≠ 1 := fun e => h1 (Subtype.ext e)
    have gK : Subgroup.zpowers g = K :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hg) (by rw [hK, card_zp g g1])
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ v, ofAdd v = g := ⟨toAdd g, rfl⟩
    by_cases hx : x = 0
    · refine ⟨none, ?_⟩
      rw [← gK]
      refine (eqf _ none y.val g1 ?_).symm
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]
      ext <;> simp [hx]
    · refine ⟨some (x⁻¹ * y), ?_⟩
      rw [← gK]
      refine (eqf _ (some (x⁻¹ * y)) x.val g1 ?_).symm
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]
      ext <;> simp [hx]
  have comp : ∀ K : Subgroup G, A.IsComplement' K ↔ Nat.card K = p ∧ K ≠ A := by
    intro K
    constructor
    · intro h
      have hm := h.card_mul_card
      rw [hA, hG] at hm
      have hK : Nat.card K = p := Nat.eq_of_mul_eq_mul_left hp.pos hm
      refine ⟨hK, fun e => ?_⟩
      have hd := h.disjoint
      rw [e, disjoint_self] at hd
      rw [hd, Subgroup.card_bot] at hA
      exact hp.one_lt.ne hA
    · rintro ⟨hK, hne⟩
      apply Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hA, hK, hG])
      rw [disjoint_iff, ← Subgroup.card_eq_one]
      have d : Nat.card (A ⊓ K : Subgroup G) ∣ p := by
        have := Subgroup.card_dvd_of_le (inf_le_left : A ⊓ K ≤ A)
        rwa [hA] at this
      rcases (Nat.dvd_prime hp).1 d with h | h
      · exact h
      · have e1 : A ⊓ K = A := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hA])
        have e2 : A ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hK])
        exact absurd (e2.symm.trans e1) hne
  constructor
  · have : {K : Subgroup G | A.IsComplement' K} = Set.range f \ {A} := by
      ext K
      simp only [Set.mem_setOf_eq, comp, Set.mem_diff, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, hne⟩
        exact ⟨fsurj K h, hne⟩
      · rintro ⟨⟨o, rfl⟩, hne⟩
        exact ⟨cf o, hne⟩
    rw [this, Set.ncard_diff_singleton_of_mem (show A ∈ Set.range f from fsurj A hA),
      Set.ncard_range_of_injective finj, Finite.card_option, Nat.card_zmod]
    omega
  · intro K K' _ _ hne g
    have : K.map (MulAut.conj g).toMonoidHom = K := by
      have e : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
        refine MonoidHom.ext fun x => ?_
        change g * x * g⁻¹ = x
        rw [mul_comm g x, mul_inv_cancel_right]
      rw [e, Subgroup.map_id]
    rw [this]; exact hne

/-! ### Exercise 7 -/

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.07.solution` -/
theorem ex07 {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    [(P : Subgroup G).Normal] [IsMulCommutative (P : Subgroup G)] :
    (∀ K : Subgroup G, Nat.card K = (P : Subgroup G).index ↔ (P : Subgroup G).IsComplement' K) ∧
    (∀ K K' : Subgroup G, Nat.card K = (P : Subgroup G).index →
      Nat.card K' = (P : Subgroup G).index →
      ∃ g : G, K.map (MulAut.conj g).toMonoidHom = K') := by
  obtain ⟨_, conj, iff⟩ :=
    Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall.average (P : Subgroup G)
      P.card_coprime_index
  refine ⟨fun K => (iff K).symm, fun K K' hK hK' => ?_⟩
  obtain ⟨a, ha⟩ := conj K K' ((iff K).2 hK) ((iff K').2 hK')
  exact ⟨a.1, ha⟩

/-! ### Exercise 8 -/

/-- Step 6: a section whose factor set is the coboundary of `c'` can be corrected. -/
lemma step6 {G Q : Type*} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q) (s c' : Q → G)
    (hs : ∀ x, π (s x) = x) (hc : ∀ x, c' x ∈ π.ker)
    (hf : ∀ x y, s x + s y - s (x + y) = c' y - c' (x + y) + c' x) :
    ∃ h : Q →+ G, (∀ x, h x = s x - c' x) ∧ IsCompl π.ker h.range := by
  have add : ∀ x y, s (x + y) - c' (x + y) = (s x - c' x) + (s y - c' y) := by
    intro x y
    have h := hf x y
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero]
    rw [← h]; abel
  let h : Q →+ G := AddMonoidHom.mk' (fun x => s x - c' x) add
  have sec : ∀ x, π (h x) = x := by
    intro x
    change π (s x - c' x) = x
    rw [map_sub, hs, AddMonoidHom.mem_ker.1 (hc x), sub_zero]
  refine ⟨h, fun _ => rfl, ?_, ?_⟩
  · rw [AddSubgroup.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker, sec] at hx
    rw [hx, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro g _
    refine AddSubgroup.mem_sup.2 ⟨g - h (π g), ?_, h (π g), ⟨_, rfl⟩, sub_add_cancel _ _⟩
    rw [AddMonoidHom.mem_ker, map_sub, sec, sub_self]

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.08.solution` -/
theorem ex08 :
    let A : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples 2
    let π : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    let s : ZMod 2 → ZMod 4 := ![0, 1]
    let f : ZMod 2 → ZMod 2 → ZMod 4 := fun x y => s x + s y - s (x + y)
    let c : ZMod 2 → ZMod 4 := fun x => ∑ z, f x z
    -- step 1
    (Function.Surjective π ∧ π.ker = A ∧ Nat.card A = 2 ∧ Nat.card (ZMod 2) = 2) ∧
    -- step 2
    ((∀ x, π (s x) = x) ∧ s 0 = 0 ∧ s 1 = 1) ∧
    -- step 3
    (f 1 1 = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ f 0 0 = 0 ∧ f 0 1 = 0 ∧ f 1 0 = 0 ∧
      s 1 + s 1 = f 1 1 + s 0 ∧ ∀ x y, f x y ∈ A) ∧
    -- step 4
    (c 0 = 0 ∧ c 1 = 2 ∧ (∀ x y, 2 • f x y = c y - c (x + y) + c x) ∧
      2 • f 1 1 = 0 ∧ c 1 + c 1 - c 0 = 0) ∧
    -- step 5 is wrong
    ((∀ b ∈ A, 2 • b = 0) ∧ Nat.gcd (Nat.card A) (Nat.card (ZMod 2)) = 2 ∧
      ¬ ∃ c' : ZMod 2 → ZMod 4, (∀ x, c' x ∈ A) ∧ ∀ x, 2 • c' x = c x) ∧
    -- the conclusion is false
    ((¬ ∃ K : AddSubgroup (ZMod 4), IsCompl A K) ∧
      (∀ g : ZMod 4, addOrderOf g = 2 ↔ g = 2) ∧ (2 : ZMod 4) ∈ A) ∧
    -- step 6 is correct in general (here no `c'` exists, so it is stated for every extension)
    (∀ (G Q : Type*) [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q) (s c' : Q → G),
      (∀ x, π (s x) = x) → (∀ x, c' x ∈ π.ker) →
      (∀ x y, s x + s y - s (x + y) = c' y - c' (x + y) + c' x) →
      ∃ h : Q →+ G, (∀ x, h x = s x - c' x) ∧ IsCompl π.ker h.range) := by
  intro A π s f c
  have memA : ∀ b : ZMod 4, b ∈ A ↔ b = 0 ∨ b = 2 := by
    intro b
    constructor
    · rintro ⟨k, rfl⟩
      have key : ∀ x : ZMod 4, x * 2 = 0 ∨ x * 2 = 2 := by decide
      change k • (2 : ZMod 4) = 0 ∨ k • (2 : ZMod 4) = 2
      rw [zsmul_eq_mul]; exact key _
    · rintro (rfl | rfl)
      · exact zero_mem _
      · exact AddSubgroup.mem_zmultiples _
  have ker : π.ker = A := by
    ext b
    rw [AddMonoidHom.mem_ker, memA]
    revert b; unfold π; decide
  have ord : ∀ g : ZMod 4, addOrderOf g = 2 ↔ g = 2 := by
    intro g
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [addOrderOf_eq_prime_iff]
    revert g; decide
  have cardA : Nat.card A = 2 := by
    change Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2
    rw [Nat.card_zmultiples, (ord 2).2 rfl]
  have dbl : ∀ b ∈ A, 2 • b = 0 := by
    intro b hb
    rcases (memA b).1 hb with rfl | rfl <;> decide
  have sec : ∀ x, π (s x) = x := by unfold π s; decide
  have c1 : c 1 = 2 := by unfold c f s; decide
  refine ⟨⟨?_, ker, cardA, Nat.card_zmod 2⟩, ⟨sec, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨s x, sec x⟩
  · refine ⟨by unfold f s; decide, by decide, by unfold f s; decide, by unfold f s; decide,
      by unfold f s; decide, by unfold f s; decide, fun x y => ?_⟩
    rw [memA]; revert x y; unfold f s; decide
  · refine ⟨by unfold c f s; decide, c1, by unfold c f s; decide, by unfold f s; decide,
      by unfold c f s; decide⟩
  · refine ⟨dbl, by rw [cardA, Nat.card_zmod]; rfl, ?_⟩
    rintro ⟨c', hA, h⟩
    have := h 1
    rw [dbl _ (hA 1), c1] at this
    exact absurd this (by decide)
  · refine ⟨?_, ord, AddSubgroup.mem_zmultiples _⟩
    rintro ⟨K, hK⟩
    have h1 : (1 : ZMod 4) ∈ A ⊔ K := by rw [hK.sup_eq_top]; trivial
    obtain ⟨a, ha, k, hk, e⟩ := AddSubgroup.mem_sup.1 h1
    have two : (2 : ZMod 4) ∈ K := by
      have : k + k = 2 := by
        have key : ∀ a k : ZMod 4, (a = 0 ∨ a = 2) → a + k = 1 → k + k = 2 := by decide
        exact key a k ((memA a).1 ha) e
      rw [← this]; exact add_mem hk hk
    have := AddSubgroup.disjoint_def.1 hK.disjoint (AddSubgroup.mem_zmultiples _) two
    exact absurd this (by decide)
  · intro G Q _ _ π' s' c' hs hc hf
    exact step6 π' s' c' hs hc hf

end Arche.Lessons.Sol.L5.B8
