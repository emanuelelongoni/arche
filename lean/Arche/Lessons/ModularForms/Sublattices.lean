import Arche.Lessons.ModularForms.Lattices

open UpperHalfPlane ModularForm Finset
open scoped MatrixGroups Pointwise
noncomputable section
namespace Arche.Lessons.ModularForms.Sublattices
open Lattices

def stretch (p : ℕ) (hp : p.Prime) (z : ℍ) : ℍ :=
  ⟨p * (z : ℂ), by simp; exact mul_pos (by exact_mod_cast hp.pos) z.im_pos⟩

def shift (p : ℕ) (hp : p.Prime) (z : ℍ) (b : ℕ) : ℍ :=
  ⟨((z : ℂ)+b)/p, by
    rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
    simp
    exact div_pos z.im_pos (by exact_mod_cast hp.pos)⟩

/-- The integer coordinates in the lattice ℤz+ℤ are unique. -/
lemma coordinates (z : ℍ) {m n m' n' : ℤ} (h : (m : ℂ) * z + n = m' * z + n') :
    m = m' ∧ n = n' := by
  have := independent z (s := m - m') (t := n - n') (by push_cast; linear_combination h)
  exact ⟨by exact_mod_cast sub_eq_zero.mp this.1, by exact_mod_cast sub_eq_zero.mp this.2⟩

/-- A line in (ℤ/p)² is the kernel of a functional (x,y). Here is the subgroup of
ℤz+ℤ that lies over this line. -/
def above (p : ℕ) (z : ℍ) (x y : ZMod p) : AddSubgroup ℂ where
  carrier := {w | ∃ m n : ℤ, (m : ℂ) * z + n = w ∧ (m : ZMod p) * x + n * y = 0}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl, h⟩ ⟨m', n', rfl, h'⟩
    exact ⟨m + m', n + n', by push_cast; ring, by push_cast; linear_combination h + h'⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl, h⟩
    exact ⟨-m, -n, by push_cast; ring, by push_cast; linear_combination -h⟩

lemma mem_above {p : ℕ} {z : ℍ} {x y : ZMod p} {m n : ℤ} :
    (m : ℂ) * z + n ∈ above p z x y ↔ (m : ZMod p) * x + n * y = 0 := by
  constructor
  · rintro ⟨m', n', h, h'⟩
    obtain ⟨rfl, rfl⟩ := coordinates z h
    exact h'
  · exact fun h => ⟨m, n, rfl, h⟩

/-- nt.modforms.hecke.proof, step 2. A subgroup of index p lies over a line modulo p. -/
lemma line {p : ℕ} [Fact p.Prime] (z : ℍ) (M : AddSubgroup ℂ) (hM : M ≤ gen z 1)
    (hi : M.relIndex (gen z 1) = p) :
    ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ M = above p z x y := by
  let L := gen z 1
  let N := M.addSubgroupOf L
  have hc : Nat.card (L ⧸ N) = p := hi
  have hcyc : IsAddCyclic (L ⧸ N) := isAddCyclic_of_prime_card hc
  let e : ZMod p ≃+ L ⧸ N :=
    (ZMod.ringEquivCongr hc.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv hcyc)
  let φ : L →+ ZMod p := e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' N)
  have hφ (l : L) : φ l = 0 ↔ (l : ℂ) ∈ M := by
    change e.symm (QuotientAddGroup.mk l) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    rfl
  let a : L := ⟨z, mem_gen.mpr ⟨1, 0, by simp⟩⟩
  let b : L := ⟨1, mem_gen.mpr ⟨0, 1, by simp⟩⟩
  have hab (m n : ℤ) : ((m • a + n • b : L) : ℂ) = m * z + n := by
    simp [a, b]
  have hv (m n : ℤ) : φ (m • a + n • b) = m * φ a + n * φ b := by
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  have he : M = above p z (φ a) (φ b) := by
    ext w
    constructor
    · intro hw
      obtain ⟨m, n, rfl⟩ := mem_gen.mp (hM hw)
      rw [mul_one] at hw ⊢
      rw [mem_above, ← hv, hφ, hab]
      exact hw
    · rintro ⟨m, n, rfl, h⟩
      rwa [← hv, hφ, hab] at h
  refine ⟨φ a, φ b, ?_, he⟩
  by_contra h
  push Not at h
  have hL : gen z 1 ≤ M := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := mem_gen.mp hw
    rw [mul_one, he, mem_above, h.1, h.2]
    simp
  rw [AddSubgroup.relIndex_eq_one.mpr hL] at hi
  exact (Fact.out : p.Prime).one_lt.ne hi

/-- The converse: over each line there is a subgroup of index p. -/
lemma above_index {p : ℕ} [Fact p.Prime] (z : ℍ) (x y : ZMod p) (h : x ≠ 0 ∨ y ≠ 0) :
    above p z x y ≤ gen z 1 ∧ (above p z x y).relIndex (gen z 1) = p := by
  have hle : above p z x y ≤ gen z 1 := by
    rintro _ ⟨m, n, rfl, _⟩
    exact mem_gen.mpr ⟨m, n, by rw [mul_one]⟩
  refine ⟨hle, ?_⟩
  let f : ℤ × ℤ →+ ℂ :=
    { toFun := fun v => v.1 * z + v.2, map_zero' := by simp
      map_add' := fun v w => by push_cast [Prod.fst_add, Prod.snd_add]; ring }
  let g : ℤ × ℤ →+ ZMod p :=
    { toFun := fun v => v.1 * x + v.2 * y, map_zero' := by simp
      map_add' := fun v w => by push_cast [Prod.fst_add, Prod.snd_add]; ring }
  have hr : gen z 1 = f.range := by
    ext w
    rw [mem_gen]
    exact ⟨fun ⟨m, n, h⟩ => ⟨(m, n), by simpa [f] using h⟩,
      fun ⟨v, h⟩ => ⟨v.1, v.2, by simpa [f] using h⟩⟩
  have hk : (above p z x y).comap f = g.ker := by
    ext v
    exact mem_above
  have hs : Function.Surjective g := by
    intro c
    rcases h with h | h
    · obtain ⟨m, hm⟩ := ZMod.intCast_surjective (c / x)
      exact ⟨(m, 0), by simp [g, hm, h]⟩
    · obtain ⟨m, hm⟩ := ZMod.intCast_surjective (c / y)
      exact ⟨(0, m), by simp [g, hm, h]⟩
  rw [hr, ← AddSubgroup.index_comap, hk, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr hs]
  simp

/-- The p+1 lattices of the list. The entry `none` is ℤpz+ℤ, and `some b` is
ℤ(z+b)+ℤp = p(ℤ(z+b)/p+ℤ). -/
def entry (p : ℕ) (hp : p.Prime) (z : ℍ) : Option ℕ → Latt
  | none => base (stretch p hp z)
  | some b => dil (Units.mk0 (p : ℂ) (by exact_mod_cast hp.ne_zero)) (base (shift p hp z b))

def labels (p : ℕ) : Finset (Option ℕ) := insertNone (range p)

lemma horizontal {p : ℕ} [hp : Fact p.Prime] (z : ℍ) (x : ZMod p) (hx : x ≠ 0) :
    above p z x 0 = (entry p hp.out z none).1 := by
  change _ = gen (stretch p hp.out z) 1
  ext w
  constructor
  · rintro ⟨m, n, rfl, h⟩
    rw [mul_zero, add_zero, mul_eq_zero, or_iff_left hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, rfl⟩ := h
    exact mem_gen.mpr ⟨k, n, by simp only [stretch]; push_cast; ring⟩
  · intro hw
    obtain ⟨k, n, rfl⟩ := mem_gen.mp hw
    exact ⟨p * k, n, by simp only [stretch]; push_cast; ring, by simp⟩

lemma vertical {p : ℕ} [hp : Fact p.Prime] (z : ℍ) (x y : ZMod p) (b : ℕ) (hy : y ≠ 0)
    (hxy : x = -(b * y)) : above p z x y = (entry p hp.out z (some b)).1 := by
  change _ = Units.mk0 (p : ℂ) _ • gen (shift p hp.out z b) 1
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs : (p : ℂ) * (shift p hp.out z b : ℍ) = z + b := by
    simp only [shift]; field_simp
  rw [gen_smul, Units.val_mk0, hs, mul_one]
  ext w
  constructor
  · rintro ⟨m, n, rfl, h⟩
    have hd : ((n - m * b : ℤ) : ZMod p) = 0 := by
      push_cast
      apply (mul_eq_zero.mp (?_ : _ * y = 0)).resolve_right hy
      rw [hxy] at h
      linear_combination h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    obtain ⟨k, hk⟩ := hd
    have hk' : (n : ℂ) - m * b = p * k := by exact_mod_cast hk
    exact mem_gen.mpr ⟨m, k, by linear_combination -hk'⟩
  · intro hw
    obtain ⟨m, k, rfl⟩ := mem_gen.mp hw
    refine ⟨m, m * b + k * p, by push_cast; ring, ?_⟩
    push_cast
    rw [hxy, ZMod.natCast_self]
    ring

/-- nt.modforms.hecke.proof, step 2. The sublattices of index p in ℤz+ℤ are ℤpz+ℤ and
ℤ(z+b)+ℤp = p(ℤ(z+b)/p+ℤ) for 0 ≤ b < p, and these are different. -/
theorem sublattices {p : ℕ} [hp : Fact p.Prime] (z : ℍ) :
    Set.BijOn (entry p hp.out z) (labels p)
      {M : Latt | M.1 ≤ (base z).1 ∧ M.1.relIndex (base z).1 = p} := by
  have h0 := horizontal (p := p) z 1 one_ne_zero
  have h1 (b : ℕ) := vertical (p := p) z (-b) 1 b one_ne_zero (by rw [mul_one])
  have one0 : (1 : ℂ) ∈ (entry p hp.out z none).1 := by
    have := (mem_above (p := p) (z := z) (x := 1) (y := 0) (m := 0) (n := 1)).mpr (by simp)
    rw [h0] at this
    simpa using this
  have one1 (b : ℕ) : (1 : ℂ) ∉ (entry p hp.out z (some b)).1 := by
    rw [← h1 b]
    have := (mem_above (p := p) (z := z) (x := -b) (y := 1) (m := 0) (n := 1)).not.mpr (by simp)
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | b) _
    · change (entry p hp.out z none).1 ≤ gen z 1 ∧ _
      rw [← h0]
      exact above_index z 1 0 (Or.inl one_ne_zero)
    · change (entry p hp.out z (some b)).1 ≤ gen z 1 ∧ _
      rw [← h1 b]
      exact above_index z (-(b : ZMod p)) 1 (Or.inr one_ne_zero)
  · rintro (_ | b) hb (_ | c) hc h
    · rfl
    · exact absurd (congrArg Subtype.val h ▸ one0) (one1 c)
    · exact absurd (congrArg Subtype.val h ▸ one0) (one1 b)
    · have hm : ((1 : ℤ) : ℂ) * z + (b : ℤ) ∈ above p z (-(b : ZMod p)) 1 := mem_above.mpr (by simp)
      rw [h1 b, congrArg Subtype.val h, ← h1 c, mem_above] at hm
      have hbc : (b : ZMod p) = c := by push_cast at hm; linear_combination hm
      rw [ZMod.natCast_eq_natCast_iff] at hbc
      have lb : b < p := by simpa [labels] using hb
      have lc : c < p := by simpa [labels] using hc
      rw [hbc.eq_of_lt_of_lt lb lc]
  · rintro M ⟨hM, hi⟩
    obtain ⟨x, y, h, he⟩ := line z M.1 hM hi
    by_cases hy : y = 0
    · subst hy
      exact ⟨none, by simp [labels], Subtype.ext ((horizontal z x (by simpa using h)).symm.trans he.symm)⟩
    · refine ⟨some (-x / y).val, by simp [labels, ZMod.val_lt],
        Subtype.ext ((vertical z x y _ hy ?_).symm.trans he.symm)⟩
      rw [ZMod.natCast_zmod_val]
      field_simp

/-- F'(Λ) = pᵏ⁻¹ Σ F(Λ'), summed over the sublattices Λ' of index p. -/
def average (p k : ℕ) (F : Latt → ℂ) (L : Latt) : ℂ :=
  (p : ℂ) ^ (k - 1) * ∑ᶠ M ∈ {M : Latt | M.1 ≤ L.1 ∧ M.1.relIndex L.1 = p}, F M

/-- nt.modforms.hecke.proof, step 2. The sum over all sublattices of index p is
homogeneous again, because a dilation permutes them. -/
theorem average_homogeneous (p k : ℕ) (F : Latt → ℂ) (hF : Homogeneous k F) :
    Homogeneous k (average p k F) := by
  intro u L
  unfold average
  rw [mul_left_comm, ← smul_eq_mul ((u : ℂ) ^ (-(k : ℤ))), smul_finsum]
  congr 1
  symm
  simp_rw [smul_finsum]
  have inv (M : Latt) : dil u⁻¹ (dil u M) = M := by
    rw [dil_dil, inv_mul_cancel]; exact Subtype.ext (one_smul _ _)
  have inv' (M : Latt) : dil u (dil u⁻¹ M) = M := by
    rw [dil_dil, mul_inv_cancel]; exact Subtype.ext (one_smul _ _)
  have maps (v : ℂˣ) (L : Latt) : Set.MapsTo (dil v)
      {M : Latt | M.1 ≤ L.1 ∧ M.1.relIndex L.1 = p}
      {M : Latt | M.1 ≤ (dil v L).1 ∧ M.1.relIndex (dil v L).1 = p} := fun M hM =>
    ⟨AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr hM.1,
      (AddSubgroup.relIndex_pointwise_smul v M.1 L.1).trans hM.2⟩
  refine finsum_mem_eq_of_bijOn (dil u) ⟨maps u L, fun M _ N _ h => ?_, fun M hM => ?_⟩
    (fun M _ => (hF u M).symm)
  · rw [← inv M, h, inv]
  · exact ⟨dil u⁻¹ M, by simpa only [inv] using maps u⁻¹ (dil u L) hM, inv' M⟩

/-- nt.modforms.hecke.proof, step 2. The function on ℍ that belongs to F'. -/
theorem average_base (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (F : Latt → ℂ)
    (hF : Homogeneous k F) (z : ℍ) :
    average p k F (base z) = (p : ℂ) ^ (k - 1) * F (base (stretch p hp.out z)) +
      (∑ b ∈ range p, F (base (shift p hp.out z b))) / p := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold average
  rw [← finsum_mem_eq_of_bijOn (f := fun o => F (entry p hp.out z o)) _ (sublattices z)
    (fun _ _ => rfl), finsum_mem_coe_finset, labels, sum_insertNone, mul_add]
  congr 1
  simp only [entry, hF _ (base _), Units.val_mk0]
  rw [← mul_sum, ← mul_assoc, zpow_neg, zpow_natCast, div_eq_inv_mul]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

end Arche.Lessons.ModularForms.Sublattices
