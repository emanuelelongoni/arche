import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresFirstOnceForAll1.Classes

abbrev Clock := ZMod 12

def reduce {m : ℕ} (hm : m ∣ 12) : Clock →+ ZMod m :=
  (ZMod.castHom hm (ZMod m)).toAddMonoidHom

lemma residue {m : ℕ} (hm : m ∣ 12) (x : Clock) :
    (reduce hm x).val = x.val % m := by
  change (ZMod.castHom hm (ZMod m) x).val = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

def multiples {d : ℕ} (hd : d ∣ 12) := (reduce hd).ker

lemma mem {d : ℕ} (hd : d ∣ 12) (x : Clock) :
    x ∈ multiples hd ↔ d ∣ x.val := by
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (by decide))⟩
  rw [multiples, AddMonoidHom.mem_ker, ← (ZMod.val_injective d).eq_iff,
    residue, ZMod.val_zero, Nat.dvd_iff_mod_eq_zero]

/-- Distinct class labels represented by a multiple of d. -/
def labels (m d : ℕ) : Finset ℕ :=
  ((Finset.range 12).filter (fun i => d ∣ i)).image (fun i => i % m)

set_option maxHeartbeats 2000000 in
private theorem table : ∀ m d : Fin 13, m.val ∣ 12 → d.val ∣ 12 →
    (labels m.val d.val).card = m.val / Nat.gcd m.val d.val ∧
    ∀ i : Fin 12, i.val % m.val ∈ labels m.val d.val ↔ Nat.gcd m.val d.val ∣ i.val := by
  decide +kernel

def restrictTo {m : ℕ} (hm : m ∣ 12) (S : AddSubgroup Clock) :=
  (reduce hm).comp S.subtype

lemma sameImage {G H K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    (f : G →+ K) (g : H →+ K) (h : f.range = g.range) :
    Nonempty ((G ⧸ f.ker) ≃+ (H ⧸ g.ker)) := by
  have bridge : Nonempty (f.range ≃+ g.range) := by
    rw [h]
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨e⟩ := bridge
  exact ⟨(QuotientAddGroup.quotientKerEquivRange f).trans
    (e.trans (QuotientAddGroup.quotientKerEquivRange g).symm)⟩

theorem certificate (m d : ℕ) (hm : m ∣ 12) (hd : d ∣ 12) :
    let B := multiples hd
    let U := multiples ((Nat.gcd_dvd_left m d).trans hm)
    (∀ x : Clock, x ∈ B ↔ d ∣ x.val) ∧
    (∀ x y : Clock, reduce hm x = reduce hm y ↔ x.val % m = y.val % m) ∧
    (labels m d).card = m / Nat.gcd m d ∧
    (∀ x : Clock, (∃ y ∈ B, reduce hm y = reduce hm x) ↔ x ∈ U) ∧
    (∀ x : Clock, x ∈ U ↔ Nat.gcd m d ∣ x.val) ∧
    Nonempty ((B ⧸ (restrictTo hm B).ker) ≃+ (U ⧸ (restrictTo hm U).ker)) := by
  intro B U
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hm (by decide))⟩
  have eq (x y : Clock) : reduce hm x = reduce hm y ↔ x.val % m = y.val % m := by
    rw [← (ZMod.val_injective m).eq_iff, residue, residue]
  obtain ⟨count, cover⟩ := table ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩
    ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hm hd
  have union (x : Clock) : (∃ y ∈ B, reduce hm y = reduce hm x) ↔ x ∈ U := by
    rw [show x ∈ U ↔ Nat.gcd m d ∣ x.val from mem _ x, ← cover ⟨x.val, x.val_lt⟩]
    change _ ↔ x.val % m ∈ labels m d
    simp only [labels, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, e⟩
      exact ⟨y.val, ⟨y.val_lt, (mem hd y).mp hy⟩, (eq y x).mp e⟩
    · rintro ⟨i, ⟨hi, h⟩, e⟩
      have hv : (i : Clock).val = i := (ZMod.val_natCast 12 i).trans (Nat.mod_eq_of_lt hi)
      exact ⟨i, (mem hd _).mpr (hv.symm ▸ h), (eq _ _).mpr (by rw [hv, e])⟩
  refine ⟨mem hd, eq, count, union, mem _, sameImage _ _ ?_⟩
  ext z
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.val, (union x.val).mp ⟨x.val, x.property, rfl⟩⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy, e⟩ := (union x.val).mpr x.property
    exact ⟨⟨y, hy⟩, e⟩

end Arche.Lessons.Astra.ClaimsDevAlgStructuresFirstOnceForAll1.Classes
