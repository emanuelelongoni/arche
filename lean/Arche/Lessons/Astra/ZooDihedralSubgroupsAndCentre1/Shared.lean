import Mathlib

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared
open DihedralGroup Subgroup
variable {n : ℕ} [NeZero n]

lemma twiceOne : (2 : ZMod n) = 0 ↔ n ≤ 2 := by
  have hn := NeZero.ne n
  rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
  omega

lemma twice (i : ZMod n) :
    -i = i ↔ i = 0 ∨ Even n ∧ i = ↑(n/2 : ℕ) := by
  rw [ZMod.neg_eq_self_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i.val,by omega⟩,by rw [show n / 2 = i.val by omega,ZMod.natCast_zmod_val]⟩
  · rintro (h|⟨⟨m,hm⟩,h⟩)
    · exact Or.inl h
    · have hn := NeZero.ne n
      exact Or.inr (by rw [h,ZMod.val_natCast_of_lt (by omega)]; omega)

omit [NeZero n] in
lemma rot_test (i j : ZMod n) : r i * sr j = sr j * r i ↔ -i = i := by
  simp only [r_mul_sr, sr_mul_r, sr.injEq, sub_eq_add_neg, add_right_inj]

lemma refl_test (i : ZMod n) : sr i * r 1 = r 1 * sr i ↔ n ≤ 2 := by
  rw [eq_comm,rot_test,neg_eq_iff_add_eq_zero,one_add_one_eq_two,twiceOne]

omit [NeZero n] in
lemma rot_centre (i : ZMod n) : r i ∈ center (DihedralGroup n) ↔ -i = i := by
  rw [mem_center_iff]
  refine ⟨fun h => (rot_test i 0).mp (h _).symm,fun h x => ?_⟩
  cases x with
  | r j => rw [r_mul_r,r_mul_r,add_comm]
  | sr j => exact ((rot_test i j).mpr h).symm

lemma small (hn : n ≤ 2) (x y : DihedralGroup n) : x * y = y * x := by
  have h (i : ZMod n) : -i = i := by
    rw [neg_eq_iff_add_eq_zero,← two_mul,twiceOne.mpr hn,zero_mul]
  cases x with
  | r i => exact (mem_center_iff.mp ((rot_centre i).mpr (h i)) y).symm
  | sr i =>
    cases y with
    | r j => exact ((rot_test j i).mpr (h j)).symm
    | sr j => rw [sr_mul_sr,sr_mul_sr,← neg_sub, h]

theorem centre :
    (∀ k : ZMod n, (r k * sr 0 = sr 0 * r k ↔ (r k)^2 = 1) ∧
      (sr k * r 1 = r 1 * sr k ↔ (r (1 : ZMod n))^2 = 1)) ∧
    ((r (1 : ZMod n))^2 = 1 ↔ n ≤ 2) ∧
    (n ≤ 2 → (∀ x y : DihedralGroup n, x*y = y*x) ∧ center (DihedralGroup n) = ⊤) ∧
    (3 ≤ n → ∀ x : DihedralGroup n, x ∈ center (DihedralGroup n) ↔
      x = 1 ∨ Even n ∧ x = r ↑(n/2 : ℕ)) ∧
    (Even n → 4 ≤ n → 2 * Real.pi * (↑(n/2 : ℕ) : ℝ) / n = Real.pi) ∧
    (Even n → 4 ≤ n → ∀ j : ZMod n, j + ↑(n/2 : ℕ) ≠ j ∧
      j + ↑(n/2 : ℕ) + ↑(n/2 : ℕ) = j) := by
  have sqr (k : ZMod n) : (r k)^2 = 1 ↔ -k = k := by
    rw [sq,r_mul_r,one_def,r.injEq,neg_eq_iff_add_eq_zero]
  have one : (r (1 : ZMod n))^2 = 1 ↔ n ≤ 2 := by
    rw [sqr,neg_eq_iff_add_eq_zero,one_add_one_eq_two,twiceOne]
  refine ⟨fun k => ⟨(rot_test k 0).trans (sqr k).symm,(refl_test k).trans one.symm⟩,
    one, fun h => ⟨small h,eq_top_iff.mpr (fun x _ => mem_center_iff.mpr (fun y => small h y x))⟩,?_,?_,?_⟩
  · intro hn x
    cases x with
    | r i => rw [rot_centre,twice,one_def,r.injEq,r.injEq]
    | sr i =>
      have h : sr i ∉ center (DihedralGroup n) := fun hx =>
        (by omega : ¬ n ≤ 2) ((refl_test i).mp (mem_center_iff.mp hx _).symm)
      simp [h,one_def,-r_zero]
  · rintro ⟨m,hm⟩ hn
    have h : (n : ℝ) = ↑m + ↑m := by exact_mod_cast hm
    rw [show n/2 = m by omega,div_eq_iff (by positivity : (n:ℝ) ≠ 0),h]
    ring
  · rintro ⟨m,hm⟩ hn j
    rw [show n/2 = m by omega]
    constructor
    · intro eq
      have e : (m : ZMod n) = 0 := add_left_cancel (eq.trans (add_zero j).symm)
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this
      omega
    · rw [add_assoc,← Nat.cast_add,← hm,ZMod.natCast_self,add_zero]

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared
