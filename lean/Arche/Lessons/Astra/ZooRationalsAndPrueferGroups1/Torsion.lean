import Mathlib

namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Torsion

open AddSubgroup
noncomputable section

abbrev Z := zmultiples (1 : ℚ)
abbrev Q := ℚ ⧸ Z
abbrev π := QuotientAddGroup.mk' Z
abbrev P (p : ℕ) := AddCommGroup.primaryComponent Q p
def layer (n : ℕ) := zmultiples (π (1/n))

/-- Clearing the denominator and cancelling the coprime numerator. -/
lemma den (x : ℚ) : addOrderOf (π x) = x.den := by
  have ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨x.num,?_⟩
    dsimp only
    rw [zsmul_eq_mul,mul_one,nsmul_eq_mul,mul_comm]
    exact ((eq_div_iff ne).mp (Rat.num_div_den x).symm).symm
  · let k := addOrderOf (π x)
    have h : k • π x = 0 := addOrderOf_nsmul_eq_zero _
    rw [← map_nsmul] at h
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    dsimp only at hz
    rw [zsmul_eq_mul,mul_one,nsmul_eq_mul] at hz
    have e : (k : ℚ) * x.num = (z : ℚ) * x.den := by
      rw [← div_eq_iff ne,mul_div_assoc,Rat.num_div_den,hz]
    have prod : (k : ℤ)*x.num = z*(x.den : ℤ) := by exact_mod_cast e
    apply x.reduced.symm.dvd_of_dvd_mul_right
    refine ⟨z.natAbs,?_⟩
    have abs := congrArg Int.natAbs prod
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at abs
    exact abs.trans (mul_comm _ _)

lemma unitOrder {n : ℕ} (hn : 0 < n) : addOrderOf (π (1/n)) = n := by
  rw [den]
  have h := Rat.den_div_eq_of_coprime (a := 1) (b := n) (by exact_mod_cast hn) (by simp)
  exact Int.ofNat.inj h

theorem infiniteQ : Infinite Q := by
  apply Infinite.of_injective (fun n : ℕ => π (1/(↑(n+1 : ℕ))))
  intro i j h
  have e := congrArg addOrderOf h
  dsimp only at e
  rw [unitOrder (Nat.succ_pos i),unitOrder (Nat.succ_pos j)] at e
  exact Nat.succ.inj e

lemma multiple {n : ℕ} (hn : 0 < n) (x : ℚ) (h : x.den ∣ n) :
    x ∈ zmultiples (1/(n : ℚ)) := by
  obtain ⟨k,rfl⟩ := h
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hn).ne'
  refine ⟨x.num*k,?_⟩
  dsimp only
  rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_one_div,
    mul_div_mul_right _ _ hk,Rat.num_div_den]

lemma killed {n : ℕ} (hn : 0 < n) (g : Q) : n • g = 0 ↔ g ∈ layer n := by
  constructor
  · obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Z g
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,den]
    intro h
    obtain ⟨k,hk⟩ := multiple hn x h
    dsimp only at hk
    exact ⟨k,by dsimp only; rw [← map_zsmul,hk]⟩
  · rintro ⟨z,rfl⟩
    have h : n • π (1/n) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (unitOrder hn).dvd
    rw [smul_comm,h,smul_zero]

lemma size {n : ℕ} (hn : 0 < n) : Nat.card (layer n) = n := by
  rw [layer,Nat.card_zmultiples,unitOrder hn]

lemma unique {n : ℕ} (hn : 0 < n) (H : AddSubgroup Q) (h : Nat.card H = n) : H = layer n := by
  have : Finite (layer n) := Nat.finite_of_card_ne_zero (by rw [size hn]; exact hn.ne')
  apply AddSubgroup.eq_of_le_of_card_ge _ (by rw [size hn,h])
  intro x hx
  rw [← killed hn,← h]
  exact congrArg H.subtype (show Nat.card H • (⟨x,hx⟩ : H) = 0 from card_nsmul_eq_zero')


def localization (p : ℕ) := (P p).comap π

lemma localized {p : ℕ} (hp : p.Prime) (x : ℚ) :
    x ∈ localization p ↔ ∃ k : ℕ, x.den = p^k := by
  change π x ∈ P p ↔ _
  rw [AddCommGroup.mem_primaryComponent]
  simp only [← addOrderOf_dvd_iff_nsmul_eq_zero,den]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨j,e⟩
  · rintro ⟨k,h⟩
    exact ⟨k,h.dvd⟩

lemma integerUnion {p : ℕ} (hp : p.Prime) (x : ℚ) :
    x ∈ localization p ↔ ∃ k : ℕ, x ∈ zmultiples (1/((p^k : ℕ) : ℚ)) := by
  constructor
  · rw [localized hp]
    rintro ⟨k,h⟩
    exact ⟨k,multiple (pow_pos hp.pos _) x h.dvd⟩
  · rintro ⟨k,h⟩
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨k,(killed (pow_pos hp.pos _) _).mpr ?_⟩
    obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp h
    exact mem_zmultiples_iff.mpr ⟨a,by rw [← map_zsmul,ha]⟩

lemma image (p : ℕ) : (localization p).map π = P p :=
  AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective Z) _

lemma quotient (p : ℕ) :
    Nonempty ((localization p ⧸ Z.addSubgroupOf (localization p)) ≃+ P p) := by
  let f : localization p →+ P p := (π.comp (localization p).subtype).codRestrict (P p)
    (fun x => x.property)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk'_surjective Z x.val
    exact ⟨⟨r,show π r ∈ P p from hr.symm ▸ x.property⟩,Subtype.ext hr⟩
  have ker : Z.addSubgroupOf (localization p) = f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker,Subtype.ext_iff]
    change x.val ∈ Z ↔ (QuotientAddGroup.mk x.val : Q) = 0
    exact (QuotientAddGroup.eq_zero_iff (N := Z) x.val).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

lemma layers {p : ℕ} (hp : p.Prime) (x : Q) :
    x ∈ P p ↔ ∃ k : ℕ, x ∈ layer (p^k) := by
  rw [← image,AddSubgroup.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨k,h⟩ := (integerUnion hp r).mp hr
    obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp h
    exact ⟨k,mem_zmultiples_iff.mpr ⟨a,by rw [← map_zsmul,ha]⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp h
    exact ⟨_,(integerUnion hp _).mpr ⟨k,zsmul_mem_zmultiples _ a⟩,by rw [map_zsmul,ha]⟩


theorem certificate :
    (∀ x : ℚ, addOrderOf (π x) = x.den) ∧
    (∀ x : Q, IsOfFinAddOrder x) ∧
    (∀ n : ℕ, 0 < n → addOrderOf (π (1/n)) = n) ∧ Infinite Q ∧
    (∀ n : ℕ, 0 < n → (∀ g : Q, n • g = 0 ↔ g ∈ layer n) ∧
      IsAddCyclic (layer n) ∧ Nat.card (layer n) = n ∧
      ∀ H : AddSubgroup Q, Nat.card H = n → H = layer n) ∧
    (∀ H : AddSubgroup Q, Finite H → IsAddCyclic H) ∧
    (∀ p : ℕ, p.Prime →
      (∀ r : ℚ, r ∈ localization p ↔ ∃ k : ℕ, r.den = p^k) ∧
      (∀ r : ℚ, r ∈ localization p ↔ ∃ k : ℕ, r ∈ zmultiples (1/((p^k : ℕ) : ℚ))) ∧
      (localization p).map π = P p ∧
      Nonempty ((localization p ⧸ Z.addSubgroupOf (localization p)) ≃+ P p) ∧
      (∀ g : Q, g ∈ P p ↔ ∃ k : ℕ, g ∈ layer (p^k)) ∧
      ∀ k : ℕ, IsAddCyclic (layer (p^k)) ∧ Nat.card (layer (p^k)) = p^k) := by
  refine ⟨den,?_,fun _ h => unitOrder h,infiniteQ,fun _ h =>
    ⟨killed h,isAddCyclic_zmultiples _,size h,unique h⟩,?_,fun p hp =>
    ⟨localized hp,integerUnion hp,image p,quotient p,layers hp,
      fun k => ⟨isAddCyclic_zmultiples _,size (pow_pos hp.pos k)⟩⟩⟩
  · intro x
    obtain ⟨q,rfl⟩ := QuotientAddGroup.mk'_surjective Z x
    rw [← addOrderOf_pos_iff,den]
    exact q.den_pos
  · intro H h
    rw [unique (Nat.card_pos (α := H)) H rfl]
    exact isAddCyclic_zmultiples _

end
end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Torsion
