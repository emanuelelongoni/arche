import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count
import Mathlib

/-!
Certificates for worked solutions: the subgroup lattice of the dihedral group, and seven
exercises on well defined maps.
-/

namespace Arche.Lessons.Sol.L2.B33

open DihedralGroup Subgroup
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups

/-! ## The subgroups of the dihedral group -/

section Dihedral

variable {n : ℕ} [NeZero n]

def Cj (A B : Subgroup (DihedralGroup n)) : Prop :=
  ∃ g, A.map (MulAut.conj g).toMonoidHom = B

omit [NeZero n] in
lemma mem_cj {g y : DihedralGroup n} {A : Subgroup (DihedralGroup n)} :
    y ∈ A.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [mul_assoc] using hz
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

instance cjSetoid (n : ℕ) : Setoid (Subgroup (DihedralGroup n)) where
  r := Cj
  iseqv := by
    refine ⟨fun A => ⟨1, ?_⟩, ?_, ?_⟩
    · ext y; simp
    · rintro A B ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      ext y; simp [mul_assoc]
    · rintro A B C ⟨g, rfl⟩ ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      ext y; simp [mul_assoc]

omit [NeZero n] in
lemma R_conj (d : ℕ) (g : DihedralGroup n) : (R n d).map (MulAut.conj g).toMonoidHom = R n d := by
  ext y
  rw [mem_cj]
  cases g with
  | r i =>
    cases y with
    | r j => rw [inv_r, r_mul_r, r_mul_r, show -i + j + i = j by ring]
    | sr j => rw [inv_r, r_mul_sr, sr_mul_r]; simp [no_sr]
  | sr i =>
    cases y with
    | r j =>
      rw [inv_sr, sr_mul_r, sr_mul_sr, show i - (i + j) = -j by ring, ← inv_r, inv_mem_iff]
    | sr j => rw [inv_sr, sr_mul_sr, r_mul_sr]; simp [no_sr]

variable {d : ℕ}

omit [NeZero n] in
lemma H_conj_r (hd : d ∣ n) (k i : ZMod n) :
    (H n d k).map (MulAut.conj (r i)).toMonoidHom = H n d (k - 2 * i) := by
  ext y
  rw [mem_cj]
  cases y with
  | r j => rw [inv_r, r_mul_r, r_mul_r, r_mem_H hd, r_mem_H hd, show -i + j + i = j by ring]
  | sr j =>
    rw [inv_r, r_mul_sr, sr_mul_r, sr_mem_H hd, sr_mem_H hd,
      show j - -i + i = j + 2 * i by ring, map_add, map_sub, eq_sub_iff_add_eq]

omit [NeZero n] in
lemma H_conj_sr (hd : d ∣ n) (k i : ZMod n) :
    (H n d k).map (MulAut.conj (sr i)).toMonoidHom = H n d (2 * i - k) := by
  ext y
  rw [mem_cj]
  cases y with
  | r j =>
    rw [inv_sr, sr_mul_r, sr_mul_sr, r_mem_H hd, r_mem_H hd,
      show i - (i + j) = -j by ring, map_neg, neg_eq_zero]
  | sr j =>
    rw [inv_sr, sr_mul_sr, r_mul_sr, sr_mem_H hd, sr_mem_H hd,
      show i - (j - i) = 2 * i - j by ring, map_sub, map_sub, sub_eq_iff_eq_add,
      eq_sub_iff_add_eq, eq_comm, add_comm]

lemma gcd_two (d : ℕ) : Nat.gcd d 2 = if Even d then 2 else 1 := by
  split_ifs with h
  · exact Nat.gcd_eq_right (even_iff_two_dvd.mp h)
  · exact Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)

omit [NeZero n] in
/-- The conjugates of `⟨r^d, s r^a⟩` among the groups with the same `d`. -/
lemma H_conj_iff (hd : d ∣ n) (a b : ℕ) :
    Cj (H n d (a : ZMod n)) (H n d (b : ZMod n)) ↔ a % Nat.gcd d 2 = b % Nat.gcd d 2 := by
  have hg : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left _ _
  have key : a % Nat.gcd d 2 = b % Nat.gcd d 2 ↔
      ∃ i : ℤ, ((b : ℤ) : ZMod d) = ((a - 2 * i : ℤ) : ZMod d) ∨
        ((b : ℤ) : ZMod d) = ((2 * i - a : ℤ) : ZMod d) := by
    simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
    change Nat.ModEq (Nat.gcd d 2) a b ↔ _
    rw [Nat.modEq_iff_dvd]
    constructor
    · intro h
      have hb := Int.gcd_eq_gcd_ab (d : ℤ) 2
      have h2 : Int.gcd (d : ℤ) 2 = Nat.gcd d 2 := rfl
      rw [h2] at hb
      obtain ⟨t, ht⟩ := h
      refine ⟨-(Int.gcdB d 2 * t), Or.inl ⟨-(Int.gcdA d 2 * t), ?_⟩⟩
      linear_combination (-1 : ℤ) * ht - t * hb
    · rintro ⟨i, h | h⟩
      · have h1 : ((Nat.gcd d 2 : ℕ) : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hg
        have h2 : ((Nat.gcd d 2 : ℕ) : ℤ) ∣ 2 * i :=
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d 2)).mul_right i
        have := dvd_add (h1.trans h) h2
        have e : (b : ℤ) - a = -(a - 2 * i - b + 2 * i) := by ring
        rw [e, dvd_neg]; exact this
      · have h1 : ((Nat.gcd d 2 : ℕ) : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hg
        have h2 : ((Nat.gcd d 2 : ℕ) : ℤ) ∣ 2 * (i - a) :=
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d 2)).mul_right _
        have := dvd_sub h2 (h1.trans h)
        have e : (b : ℤ) - a = 2 * (i - a) - (2 * i - a - b) := by ring
        rw [e]; exact this
  rw [key]
  have red_cast : ∀ z : ℤ, red hd (z : ZMod n) = (z : ZMod d) := fun z => map_intCast _ z
  constructor
  · rintro ⟨g, hg'⟩
    cases g with
    | r i =>
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      rw [H_conj_r hd, H_eq hd] at hg'
      refine ⟨j, Or.inl ?_⟩
      have := hg'.symm
      rw [← red_cast, ← red_cast]
      push_cast at this ⊢; exact this
    | sr i =>
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      rw [H_conj_sr hd, H_eq hd] at hg'
      refine ⟨j, Or.inr ?_⟩
      have := hg'.symm
      rw [← red_cast, ← red_cast]
      push_cast at this ⊢; exact this
  · rintro ⟨i, h | h⟩
    · refine ⟨r (i : ZMod n), ?_⟩
      rw [H_conj_r hd, H_eq hd]
      rw [← red_cast, ← red_cast] at h
      push_cast at h ⊢; exact h.symm
    · refine ⟨sr (i : ZMod n), ?_⟩
      rw [H_conj_sr hd, H_eq hd]
      rw [← red_cast, ← red_cast] at h
      push_cast at h ⊢; exact h.symm

/-- The number of conjugates of `⟨r^d, s r^a⟩`, times `gcd d 2`, is `d`. -/
lemma card_conjugates (hd : d ∣ n) (a : ℕ) :
    Nat.card {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B} * Nat.gcd d 2 = d := by
  have hn := NeZero.ne n
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  set g := Nat.gcd d 2 with hg
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ two_pos
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have mul : g * (d / g) = d := Nat.mul_div_cancel' gd
  have lt : ∀ t : Fin (d / g), a % g + g * t.val < d := by
    intro t
    have h1 : a % g < g := Nat.mod_lt _ gpos
    have h2 : g * (t.val + 1) ≤ g * (d / g) := Nat.mul_le_mul_left _ t.isLt
    rw [mul, Nat.mul_add, mul_one] at h2
    omega
  have md : ∀ t : ℕ, (a % g + g * t) % g = a % g := by
    intro t; rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  let F : Fin (d / g) → {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B} :=
    fun t => ⟨H n d ((a % g + g * t.val : ℕ) : ZMod n),
      (H_conj_iff hd _ _).mpr (md t.val).symm⟩
  have bij : Function.Bijective F := by
    constructor
    · intro s t h
      have := (distinct hd hd (lt s) (lt t) (congrArg Subtype.val h)).2
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left gpos (Nat.add_left_cancel this))
    · rintro ⟨B, c, hc⟩
      have : ∃ b : ℕ, b < d ∧ B = H n d (b : ZMod n) := by
        have key : ∀ k : ZMod n, ∃ b : ℕ, b < d ∧ H n d k = H n d (b : ZMod n) := by
          intro k
          have : NeZero d := ⟨dpos.ne'⟩
          refine ⟨(red hd k).val, ZMod.val_lt _, (H_eq hd _ _).mpr ?_⟩
          rw [map_natCast, ZMod.natCast_zmod_val]
        cases c with
        | r i => rw [H_conj_r hd] at hc; rw [← hc]; exact key _
        | sr i => rw [H_conj_sr hd] at hc; rw [← hc]; exact key _
      obtain ⟨b, hb, rfl⟩ := this
      have hab := (H_conj_iff hd a b).mp ⟨c, hc⟩
      rw [← hg] at hab
      refine ⟨⟨b / g, Nat.div_lt_div_of_lt_of_dvd gd hb⟩, Subtype.ext ?_⟩
      change H n d ((a % g + g * (b / g) : ℕ) : ZMod n) = H n d (b : ZMod n)
      rw [hab, Nat.mod_add_div]
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_fin, mul_comm, mul]

lemma H_normal_iff (hd : d ∣ n) (a : ℕ) : (H n d (a : ZMod n)).Normal ↔ d = 1 ∨ d = 2 := by
  have card := card_conjugates hd a
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  constructor
  · intro hN
    have : Nat.card {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      have key : ∀ B : {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B},
          B.val = H n d (a : ZMod n) := by
        rintro ⟨B, hB⟩
        obtain ⟨g, hg⟩ := hB
        change B = _
        rw [← hg]
        ext y
        rw [mem_cj]
        constructor
        · intro h
          have := hN.conj_mem _ h g
          simpa [mul_assoc] using this
        · intro h
          have := hN.conj_mem _ h g⁻¹
          simpa using this
      exact ⟨⟨fun x y => Subtype.ext ((key x).trans (key y).symm)⟩,
        ⟨⟨_, Setoid.refl' (cjSetoid n) _⟩⟩⟩
    rw [this, one_mul] at card
    have h2 : d ∣ 2 := card ▸ Nat.gcd_dvd_right d 2
    have := Nat.le_of_dvd two_pos h2
    omega
  · intro h
    have g : Nat.gcd d 2 = d := by rcases h with rfl | rfl <;> decide
    rw [g] at card
    have one : Nat.card {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B} = 1 :=
      Nat.eq_of_mul_eq_mul_right dpos (by rw [card, one_mul])
    have sub := (Nat.card_eq_one_iff_unique.mp one).1
    constructor
    intro y hy c
    have e : (H n d (a : ZMod n)).map (MulAut.conj c).toMonoidHom = H n d (a : ZMod n) :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨_, c, rfl⟩ : {B : Subgroup (DihedralGroup n) // Cj (H n d (a : ZMod n)) B})
        ⟨_, Setoid.refl' (cjSetoid n) _⟩)
    rw [← e, mem_cj]
    simpa [mul_assoc] using hy

omit [NeZero n] in
lemma R_normal (d : ℕ) : (R n d).Normal := by
  constructor
  intro y hy g
  rw [← R_conj d g, mem_cj]
  simpa [mul_assoc] using hy

omit [NeZero n] in
lemma R_le_R {a b : ℕ} (_ha : a ∣ n) (hb : b ∣ n) : R n a ≤ R n b ↔ b ∣ a := by
  rw [R, zpowers_le, r_mem_R hb, map_natCast, ZMod.natCast_eq_zero_iff]

lemma classes_count :
    Nat.card (Quotient (cjSetoid n)) = 2 * n.divisors.card + (n.divisors.filter Even).card := by
  have dv : ∀ d : n.divisors, d.val ∣ n := fun d => (Nat.mem_divisors.mp d.2).1
  have dm : ∀ {d : ℕ}, d ∣ n → d ∈ n.divisors := fun h => Nat.mem_divisors.mpr ⟨h, NeZero.ne n⟩
  let F : (Σ d : n.divisors, Unit ⊕ Fin (Nat.gcd d.val 2)) → Quotient (cjSetoid n) :=
    fun p => Quotient.mk _ (Sum.elim (fun _ => R n p.1.val) (fun a => H n p.1.val (a.val : ZMod n)) p.2)
  have noRH : ∀ (a b : ℕ) (k : ZMod n), ¬ Cj (R n a) (H n b k) := by
    rintro a b k ⟨g, hg⟩
    rw [R_conj] at hg
    exact no_sr n a k (hg ▸ sr_self n b k)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨d, x⟩ ⟨e, y⟩ h
      have h := Quotient.exact h
      rcases x with x | a <;> rcases y with y | b <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · obtain ⟨g, hg⟩ := h
        rw [R_conj] at hg
        obtain rfl : d = e := Subtype.ext (R_eq (dv d) (dv e) hg)
        rfl
      · exact (noRH _ _ _ h).elim
      · exact (noRH _ _ _ (Setoid.symm' (cjSetoid n) h)).elim
      · have m : H n d.val (a.val : ZMod n) ⊓ R n 1 = R n d.val := meet (dv d) _
        obtain ⟨g, hg⟩ := h
        have de : d = e := by
          apply Subtype.ext
          apply R_eq (dv d) (dv e)
          have := congrArg (fun T : Subgroup (DihedralGroup n) => T.map (MulAut.conj g).toMonoidHom) m
          rw [map_inf_eq _ _ _ (MulAut.conj g).injective, hg, R_conj, R_conj, meet (dv e)] at this
          exact this.symm
        subst de
        have hab := (H_conj_iff (dv d) a.val b.val).mp ⟨g, hg⟩
        rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hab
        rw [Fin.ext hab]
    · intro q
      induction q using Quotient.inductionOn with
      | h A =>
        obtain ⟨d, hd, rfl | ⟨k, _, rfl⟩⟩ := classify A
        · exact ⟨⟨⟨d, dm hd⟩, Sum.inl ()⟩, rfl⟩
        · have gpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right _ two_pos
          refine ⟨⟨⟨d, dm hd⟩, Sum.inr ⟨k % Nat.gcd d 2, Nat.mod_lt _ gpos⟩⟩,
            Quotient.sound ?_⟩
          exact (H_conj_iff hd _ _).mpr (Nat.mod_mod _ _)
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  rw [Finset.sum_coe_sort n.divisors (fun d => 1 + Nat.gcd d 2), Finset.card_filter,
    Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [gcd_two]
  split_ifs <;> rfl

omit [NeZero n] in
lemma H_one (a : ℕ) : H n 1 (a : ZMod n) = ⊤ := by
  rw [← H_top (n := n)]
  exact (H_eq (one_dvd n) _ _).mpr (Subsingleton.elim _ _)

lemma normal_iff (A : Subgroup (DihedralGroup n)) :
    A.Normal ↔ (∃ d, d ∣ n ∧ A = R n d) ∨ A = ⊤ ∨
      (2 ∣ n ∧ (A = H n 2 0 ∨ A = H n 2 1)) := by
  constructor
  · intro hA
    obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := classify A
    · exact Or.inl ⟨d, hd, rfl⟩
    · rcases (H_normal_iff hd k).mp hA with rfl | rfl
      · exact Or.inr (Or.inl (H_one k))
      · refine Or.inr (Or.inr ⟨hd, ?_⟩)
        interval_cases k
        · exact Or.inl (by rw [Nat.cast_zero])
        · exact Or.inr (by rw [Nat.cast_one])
  · rintro (⟨d, _, rfl⟩ | rfl | ⟨h2, rfl | rfl⟩)
    · exact R_normal d
    · infer_instance
    · simpa using (H_normal_iff h2 0).mpr (Or.inr rfl)
    · simpa using (H_normal_iff h2 1).mpr (Or.inr rfl)

lemma normal_count :
    Nat.card {A : Subgroup (DihedralGroup n) // A.Normal} =
      n.divisors.card + if Even n then 3 else 1 := by
  have dv : ∀ d : n.divisors, d.val ∣ n := fun d => (Nat.mem_divisors.mp d.2).1
  have dm : ∀ {d : ℕ}, d ∣ n → d ∈ n.divisors := fun h => Nat.mem_divisors.mpr ⟨h, NeZero.ne n⟩
  have hRH : ∀ (a b : ℕ) (k : ZMod n), R n a ≠ H n b k :=
    fun a b k h => no_sr n a k (h ▸ sr_self n b k)
  have htop : ∀ a : ℕ, R n a ≠ ⊤ := fun a h => no_sr n a 0 (h ▸ mem_top _)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = if Even n then 2 else 0 := ⟨_, rfl⟩
  have h2 : ∀ i : Fin t, 2 ∣ n := by
    intro i
    by_cases h : Even n
    · exact even_iff_two_dvd.mp h
    · have := i.isLt; simp [ht, h] at this
  have lt2 : ∀ i : Fin t, i.val < 2 := by
    intro i; have := i.isLt; split_ifs at ht <;> omega
  have nH : ∀ i : Fin t, (H n 2 (i.val : ZMod n)).Normal :=
    fun i => (H_normal_iff (h2 i) _).mpr (Or.inr rfl)
  have neTop : ∀ i : Fin t, H n 2 (i.val : ZMod n) ≠ ⊤ := by
    intro i h
    rw [← H_one (n := n) 0] at h
    exact absurd (distinct (h2 i) (one_dvd n) (lt2 i) zero_lt_one h).1 (by decide)
  let F : (n.divisors ⊕ Unit) ⊕ Fin t → {A : Subgroup (DihedralGroup n) // A.Normal} :=
    Sum.elim (Sum.elim (fun d => ⟨R n d.val, R_normal _⟩) (fun _ => ⟨⊤, inferInstance⟩))
      (fun i => ⟨H n 2 (i.val : ZMod n), nH i⟩)
  have bij : Function.Bijective F := by
    constructor
    · rintro ((d | u) | i) ((e | v) | j) h <;> have h := congrArg Subtype.val h <;>
        dsimp only [F, Sum.elim_inl, Sum.elim_inr] at h
      · obtain rfl : d = e := Subtype.ext (R_eq (dv d) (dv e) h); rfl
      · exact (htop _ h).elim
      · exact (hRH _ _ _ h).elim
      · exact (htop _ h.symm).elim
      · rfl
      · exact (neTop _ h.symm).elim
      · exact (hRH _ _ _ h.symm).elim
      · exact (neTop _ h).elim
      · have := (distinct (h2 i) (h2 j) (lt2 i) (lt2 j) h).2
        rw [Fin.ext this]
    · rintro ⟨A, hA⟩
      rcases (normal_iff A).mp hA with ⟨d, hd, rfl⟩ | rfl | ⟨hn, h⟩
      · exact ⟨Sum.inl (Sum.inl ⟨d, dm hd⟩), rfl⟩
      · exact ⟨Sum.inl (Sum.inr ()), rfl⟩
      · have t2 : t = 2 := by simp [ht, even_iff_two_dvd.mpr hn]
        rcases h with rfl | rfl
        · refine ⟨Sum.inr ⟨0, by omega⟩, Subtype.ext ?_⟩
          change H n 2 ((0 : ℕ) : ZMod n) = _
          rw [Nat.cast_zero]
        · refine ⟨Sum.inr ⟨1, by omega⟩, Subtype.ext ?_⟩
          change H n 2 ((1 : ℕ) : ZMod n) = _
          rw [Nat.cast_one]
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_sum, Nat.card_sum, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Unit), Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_unit, ht]
  split_ifs <;> omega

lemma maximal_iff (A : Subgroup (DihedralGroup n)) :
    IsCoatom A ↔ A = R n 1 ∨ ∃ p k : ℕ, p.Prime ∧ p ∣ n ∧ k < p ∧ A = H n p k := by
  have htop : ∀ a : ℕ, R n a ≠ ⊤ := fun a h => no_sr n a 0 (h ▸ mem_top _)
  have Hne : ∀ (p : ℕ) (k : ZMod n), p ∣ n → p ≠ 1 → H n p k ≠ ⊤ := by
    intro p k hp h1 h
    have : H n p k = H n 1 ((0 : ℕ) : ZMod n) := by rw [H_one, h]
    have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp (NeZero.pos n)
    have e := meet hp k
    rw [this, meet (one_dvd n)] at e
    exact h1 (R_eq (one_dvd n) hp e).symm
  have coR : IsCoatom (R n 1) := by
    refine ⟨htop 1, fun B hB => ?_⟩
    obtain ⟨e, he, rfl | ⟨l, _, rfl⟩⟩ := classify B
    · exact absurd hB (not_lt_of_ge ((R_le_R he (one_dvd n)).mpr (one_dvd e)))
    · have h1 : R n 1 ≤ H n e (l : ZMod n) := hB.le
      rw [R, zpowers_le, r_mem_H he, map_natCast, ZMod.natCast_eq_zero_iff,
        Nat.dvd_one] at h1
      subst h1
      exact H_one l
  have coH : ∀ p k : ℕ, p.Prime → p ∣ n → k < p → IsCoatom (H n p (k : ZMod n)) := by
    intro p k hp hpn hk
    refine ⟨Hne p _ hpn hp.ne_one, fun B hB => ?_⟩
    have s : sr (k : ZMod n) ∈ B := hB.le (sr_self _ _ _)
    have rp : r (p : ZMod n) ∈ B := hB.le (R_le_H n p _ (mem_zpowers _))
    obtain ⟨e, he, rfl | ⟨l, _, rfl⟩⟩ := classify B
    · exact (no_sr _ _ _ s).elim
    · rw [r_mem_H he, map_natCast, ZMod.natCast_eq_zero_iff] at rp
      rcases (Nat.dvd_prime hp).mp rp with h | h
      · subst h; exact H_one l
      · subst h
        rw [sr_mem_H he] at s
        exact absurd hB (by rw [(H_eq he _ _).mpr s]; exact lt_irrefl _)
  constructor
  · intro hA
    obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := classify A
    · left
      rcases eq_or_lt_of_le ((R_le_R hd (one_dvd n)).mpr (one_dvd d)) with h | h
      · exact h
      · exact absurd (hA.2 _ h) (htop 1)
    · right
      have d1 : d ≠ 1 := by
        rintro rfl; exact hA.1 (H_one k)
      have hp := Nat.minFac_prime d1
      have pd := Nat.minFac_dvd d
      have pn : d.minFac ∣ n := pd.trans hd
      have le : H n d (k : ZMod n) ≤ H n d.minFac (k : ZMod n) := by
        rw [H, closure_le]
        rintro _ (rfl | rfl)
        · change r (d : ZMod n) ∈ H n d.minFac (k : ZMod n)
          rw [r_mem_H pn, map_natCast, ZMod.natCast_eq_zero_iff]
          exact pd
        · exact sr_self _ _ _
      have eq : H n d (k : ZMod n) = H n d.minFac (k : ZMod n) := by
        rcases eq_or_lt_of_le le with h | h
        · exact h
        · exact absurd (hA.2 _ h) (Hne _ _ pn hp.ne_one)
      refine ⟨d.minFac, k % d.minFac, hp, pn, Nat.mod_lt _ hp.pos, eq.trans ?_⟩
      exact (H_eq pn _ _).mpr (by rw [map_natCast, map_natCast, ZMod.natCast_mod])
  · rintro (rfl | ⟨p, k, hp, hpn, hk, rfl⟩)
    · exact coR
    · exact coH p k hp hpn hk

/-- The table, the case `n = 2`, and the normal subgroups for odd `n`. -/
lemma dihedral_table :
    (∀ p ∈ [(3, 6, 3, 4), (4, 10, 6, 8), (5, 8, 3, 4), (6, 16, 7, 10), (7, 10, 3, 4),
        (8, 19, 7, 11), (9, 16, 4, 6), (10, 22, 7, 10), (12, 34, 9, 16)], ∀ _ : NeZero p.1,
      (Nat.card (Subgroup (DihedralGroup p.1)),
        Nat.card {A : Subgroup (DihedralGroup p.1) // A.Normal},
        Nat.card (Quotient (cjSetoid p.1))) = p.2) ∧
    (Nat.card (Subgroup (DihedralGroup 2)) = 5 ∧
      (∀ A : Subgroup (DihedralGroup 2), A.Normal) ∧ IsKleinFour (DihedralGroup 2)) ∧
    (∀ (n : ℕ) [NeZero n], Odd n → ∀ A : Subgroup (DihedralGroup n),
      A.Normal ↔ (∃ k, k ∣ n ∧ A = R n k) ∨ A = ⊤) := by
  have count := fun n (_ : NeZero n) =>
    (Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count.certificate n).1
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp inst
    rw [count p.1 inst, normal_count, classes_count]
    revert inst
    fin_cases hp <;> intro _ <;> decide
  · rw [count 2 inferInstance]; decide
  · intro A
    have comm : ∀ a b : DihedralGroup 2, a * b = b * a := by decide
    exact ⟨fun x hx g => by rw [comm g x, mul_inv_cancel_right]; exact hx⟩
  · infer_instance
  · intro n _ hn A
    have : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
    rw [normal_iff]
    simp [this]

/-- `x.grp.order.subgroup-lattice.18.solution`.
`R n k` is `⟨r^k⟩` and `H n k a` is `⟨r^k, sr a⟩`; in Mathlib `sr a = s r^a`, so
`⟨r^k, r^i s⟩` is `H n k (-i)`. -/
theorem dihedral_lattice (n : ℕ) [NeZero n] :
    -- the number of subgroups, of normal subgroups and of classes
    Nat.card (Subgroup (DihedralGroup n)) = n.divisors.card + ∑ d ∈ n.divisors, d ∧
    Nat.card {A : Subgroup (DihedralGroup n) // A.Normal} =
      n.divisors.card + (if Even n then 3 else 1) ∧
    Nat.card (Quotient (cjSetoid n)) = 2 * n.divisors.card + (n.divisors.filter Even).card ∧
    Nat.card {A : Subgroup (DihedralGroup n) // A ≤ R n 1} = n.divisors.card ∧
    Nat.card {A : Subgroup (DihedralGroup n) // ∃ i, sr i ∈ A} = ∑ d ∈ n.divisors, d ∧
    -- every subgroup is one of the listed ones
    (∀ A : Subgroup (DihedralGroup n),
      ∃ k, k ∣ n ∧ (A = R n k ∨ ∃ i : ℕ, i < k ∧ A = H n k i)) ∧
    -- rotation subgroups
    (∀ k, k ∣ n → R n k = zpowers (r (k : ZMod n)) ∧ Nat.card (R n k) = n / k ∧ (R n k).Normal) ∧
    (∀ k l, k ∣ n → l ∣ n → (R n k ≤ R n l ↔ l ∣ k)) ∧
    -- the others
    (∀ k (hk : k ∣ n), ∀ i : ZMod n,
      H n k (-i) = closure {r (k : ZMod n), sr (-i)} ∧
      H n k (-i) ⊓ R n 1 = R n k ∧ R n k ≤ H n k (-i) ∧
      Nat.card (H n k (-i)) = 2 * Nat.card (R n k) ∧
      (∀ j : ZMod n, sr (-j) ∈ H n k (-i) ↔
        ZMod.castHom hk (ZMod k) j = ZMod.castHom hk (ZMod k) i)) ∧
    (∀ k l i j : ℕ, k ∣ n → l ∣ n → i < k → j < l → H n k i = H n l j → k = l ∧ i = j) ∧
    -- conjugation
    (∀ i : ZMod n, r 1 * sr (-i) * (r 1)⁻¹ = sr (-(i + 2)) ∧
      sr 0 * sr (-i) * (sr 0)⁻¹ = (sr i : DihedralGroup n)) ∧
    (∀ k, k ∣ n → ∀ a b : ℕ,
      (Cj (H n k a) (H n k b) ↔ a % Nat.gcd k 2 = b % Nat.gcd k 2) ∧
      Nat.card {B // Cj (H n k (a : ZMod n)) B} * Nat.gcd k 2 = k ∧
      ((H n k (a : ZMod n)).Normal ↔ k = 1 ∨ k = 2)) ∧
    -- the normal subgroups
    (∀ A : Subgroup (DihedralGroup n), A.Normal ↔ (∃ k, k ∣ n ∧ A = R n k) ∨ A = ⊤ ∨
      (2 ∣ n ∧ (A = H n 2 0 ∨ A = H n 2 1))) ∧
    (∀ k, k ∣ n → ∀ (a : ℕ) B, Cj (H n k (a : ZMod n)) B → ∃ b : ℕ, b < k ∧ B = H n k b) ∧
    (2 ∣ n → (H n 2 0).index = 2 ∧ (H n 2 1).index = 2 ∧
      H n 2 1 = closure {r (2 : ZMod n), r 1 * sr 0}) ∧
    -- the maximal subgroups
    (∀ A : Subgroup (DihedralGroup n),
      IsCoatom A ↔ A = R n 1 ∨ ∃ p k : ℕ, p.Prime ∧ p ∣ n ∧ k < p ∧ A = H n p k) ∧
    -- the table, `n = 2`, and odd `n`
  (
    (∀ p ∈ [(3, 6, 3, 4), (4, 10, 6, 8), (5, 8, 3, 4), (6, 16, 7, 10), (7, 10, 3, 4),
        (8, 19, 7, 11), (9, 16, 4, 6), (10, 22, 7, 10), (12, 34, 9, 16)], ∀ _ : NeZero p.1,
      (Nat.card (Subgroup (DihedralGroup p.1)),
        Nat.card {A : Subgroup (DihedralGroup p.1) // A.Normal},
        Nat.card (Quotient (cjSetoid p.1))) = p.2) ∧
    (Nat.card (Subgroup (DihedralGroup 2)) = 5 ∧
      (∀ A : Subgroup (DihedralGroup 2), A.Normal) ∧ IsKleinFour (DihedralGroup 2)) ∧
    (∀ (n : ℕ) [NeZero n], Odd n → ∀ A : Subgroup (DihedralGroup n),
      A.Normal ↔ (∃ k, k ∣ n ∧ A = R n k) ∨ A = ⊤)) := by
  have count := Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count.certificate n
  have conjs : ∀ k, k ∣ n → ∀ (a : ℕ) B, Cj (H n k (a : ZMod n)) B →
      ∃ b : ℕ, b < k ∧ B = H n k b := by
    rintro k hk a B ⟨g, rfl⟩
    have : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hk (NeZero.pos n)).ne'⟩
    have key : ∀ c : ZMod n, ∃ b : ℕ, b < k ∧ H n k c = H n k (b : ZMod n) := fun c =>
      ⟨(red hk c).val, ZMod.val_lt _,
        (H_eq hk _ _).mpr (by rw [map_natCast, ZMod.natCast_zmod_val])⟩
    cases g with
    | r i => rw [H_conj_r hk]; exact key _
    | sr i => rw [H_conj_sr hk]; exact key _
  have two : 2 ∣ n → (H n 2 0).index = 2 ∧ (H n 2 1).index = 2 ∧
      H n 2 1 = closure {r (2 : ZMod n), r 1 * sr 0} := by
    intro h2
    have idx : ∀ c : ZMod n, (H n 2 c).index = 2 := by
      intro c
      have h := (H n 2 c).card_mul_index
      rw [card_H h2, DihedralGroup.nat_card, Nat.mul_div_cancel' h2] at h
      exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (h.trans (mul_comm _ _))
    refine ⟨idx 0, idx 1, ?_⟩
    have e : H n 2 (1 : ZMod n) = H n 2 (-1) := (H_eq h2 _ _).mpr (by
      rw [map_neg, map_one]; decide)
    rw [e, r_mul_sr, zero_sub]
    rfl
  refine ⟨count.1, normal_count, classes_count, count.2.1, count.2.2.1, classify,
    fun k hk => ⟨rfl, card_R hk, R_normal k⟩, fun k l hk hl => R_le_R hk hl, ?_,
    fun k l i j hk hl hi hj h => distinct hk hl hi hj h, ?_,
    fun k hk a b => ⟨H_conj_iff hk a b, card_conjugates hk a, H_normal_iff hk a⟩,
    normal_iff, conjs, two, maximal_iff, dihedral_table⟩
  · intro k hk i
    refine ⟨rfl, meet hk _, R_le_H _ _ _, by rw [card_H hk, card_R hk], fun j => ?_⟩
    rw [sr_mem_H hk, map_neg, map_neg, neg_inj]
  · intro i
    refine ⟨?_, ?_⟩
    · rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
    · rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring

end Dihedral

/-! ## Well defined maps -/

/-- A rule on integer names defines a map on `ℤ/m` exactly when it does not change under
`x ↦ x + m a`. -/
lemma zmod_wd {α : Type*} (m : ℕ) (g : ℤ → α) :
    (∃ f : ZMod m → α, ∀ x : ℤ, f x = g x) ↔ ∀ x a : ℤ, g (x + m * a) = g x := by
  constructor
  · rintro ⟨f, hf⟩ x a
    rw [← hf, ← hf]
    simp
  · intro h
    refine ⟨fun c => g (Function.surjInv ZMod.intCast_surjective c), fun x => ?_⟩
    have e := Function.surjInv_eq (ZMod.intCast_surjective (n := m)) (x : ZMod m)
    obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
    change g _ = g x
    obtain ⟨y, hy⟩ : ∃ y, y = Function.surjInv ZMod.intCast_surjective (x : ZMod m) := ⟨_, rfl⟩
    rw [← hy] at ha ⊢
    rw [show x = y + m * a by rw [← ha]; ring]
    exact (h _ a).symm

/-- A power `g ^ x` depends only on `x` modulo `m` exactly when `g ^ m = 1`. -/
lemma pow_wd {G : Type*} [Group G] (g : G) (m : ℕ) :
    (∃ f : ZMod m → G, ∀ x : ℤ, f x = g ^ x) ↔ g ^ m = 1 := by
  rw [zmod_wd m (fun x => g ^ x)]
  constructor
  · intro h
    simpa using h 0 1
  · intro h x a
    rw [zpow_add, zpow_mul, zpow_natCast, h, one_zpow, mul_one]

def two7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
def two5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- `x.grp.order.well-defined-map.01.solution`. -/
theorem wd_one :
    -- (a), (b), (d)
    (∃ f : ZMod 4 → ZMod 12, ∀ x : ℤ, f x = ((3 * x : ℤ) : ZMod 12)) ∧
    (∃ f : ZMod 6 → ZMod 3, ∀ x : ℤ, f x = ((x ^ 2 : ℤ) : ZMod 3)) ∧
    (∃ f : ZMod 4 → ZMod 8, ∀ x : ℤ, f x = ((x ^ 2 : ℤ) : ZMod 8)) ∧
    -- (c), (e), (f), with the witnesses
    (¬ ∃ f : ZMod 3 → ZMod 6, ∀ x : ℤ, f x = ((x ^ 2 : ℤ) : ZMod 6)) ∧
    ((0 : ZMod 3) = 3 ∧ (0 : ZMod 6) ≠ 9 ∧ (9 : ZMod 6) = 3) ∧
    (¬ ∃ f : ZMod 4 → ZMod 16, ∀ x : ℤ, f x = ((x ^ 2 : ℤ) : ZMod 16)) ∧
    ((1 : ZMod 4) = 5 ∧ (1 : ZMod 16) ≠ 25 ∧ (25 : ZMod 16) = 9) ∧
    (¬ ∃ f : ZMod 8 → ZMod 6, ∀ x : ℤ, f x = ((4 * x : ℤ) : ZMod 6)) ∧
    ((0 : ZMod 8) = 8 ∧ (0 : ZMod 6) ≠ 32 ∧ (32 : ZMod 6) = 2) ∧
    -- the differences
    (∀ x a : ℤ, (12 : ℤ) ∣ 3 * (x + 4 * a) - 3 * x ∧ (6 : ℤ) ∣ (x + 6 * a) ^ 2 - x ^ 2 ∧
      (8 : ℤ) ∣ (x + 4 * a) ^ 2 - x ^ 2) ∧
    (∀ x a : ℤ, ((x + 3 * a) ^ 2 - x ^ 2 = 6 * a * x + 9 * a ^ 2) ∧
      ((16 : ℤ) ∣ 8 * a * x + 16 * a ^ 2 ↔ Even (a * x)) ∧ ((6 : ℤ) ∣ 32 * a ↔ 3 ∣ a)) ∧
    -- (g)
    ((two7 : ZMod 7) = 2 ∧ (two5 : ZMod 5) = 2) ∧
    (∃ f : ZMod 3 → ZMod 7, ∀ x : ℤ, f x = ((two7 ^ x : (ZMod 7)ˣ) : ZMod 7)) ∧
    (∃ f : ZMod 4 → ZMod 5, ∀ x : ℤ, f x = ((two5 ^ x : (ZMod 5)ˣ) : ZMod 5)) ∧
    (¬ ∃ f : ZMod 3 → ZMod 5, ∀ x : ℤ, f x = ((two5 ^ x : (ZMod 5)ˣ) : ZMod 5)) ∧
    ((0 : ZMod 3) = 3 ∧ (2 : ZMod 5) ^ 0 = 1 ∧ (2 : ZMod 5) ^ 3 = 3 ∧ (1 : ZMod 5) ≠ 3) ∧
    ((2 : ZMod 7) ^ 3 = 1 ∧ (2 : ZMod 5) ^ 4 = 1) ∧
    -- the criterion behind (g)
    (∀ (G : Type) [Group G] (g : G) (m : ℕ),
      ((∃ f : ZMod m → G, ∀ x : ℤ, f x = g ^ x) ↔ g ^ m = 1) ∧
      (g ^ m = 1 ↔ orderOf g ∣ m)) := by
  have unitwd : ∀ {p : ℕ} (u : (ZMod p)ˣ) (m : ℕ),
      (∃ f : ZMod m → ZMod p, ∀ x : ℤ, f x = ((u ^ x : (ZMod p)ˣ) : ZMod p)) ↔ u ^ m = 1 := by
    intro p u m
    rw [zmod_wd m (fun x => ((u ^ x : (ZMod p)ˣ) : ZMod p)), ← pow_wd u m,
      zmod_wd m (fun x => u ^ x)]
    simp only [Units.val_inj]
  have diffs : ∀ x a : ℤ, (12 : ℤ) ∣ 3 * (x + 4 * a) - 3 * x ∧
      (6 : ℤ) ∣ (x + 6 * a) ^ 2 - x ^ 2 ∧ (8 : ℤ) ∣ (x + 4 * a) ^ 2 - x ^ 2 := fun x a =>
    ⟨⟨a, by ring⟩, ⟨2 * x * a + 6 * a ^ 2, by ring⟩, ⟨x * a + 2 * a ^ 2, by ring⟩⟩
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_, by decide, diffs, ?_, by decide,
    (unitwd _ _).mpr (by decide), (unitwd _ _).mpr (by decide),
    fun h => absurd ((unitwd _ _).mp h) (by decide), by decide, by decide,
    fun G _ g m => ⟨pow_wd g m, orderOf_dvd_iff_pow_eq_one.symm⟩⟩
  · rw [zmod_wd 4 (fun x => ((3 * x : ℤ) : ZMod 12))]
    intro x a
    have h : (12 : ZMod 12) = 0 := by decide
    push_cast
    linear_combination (a : ZMod 12) * h
  · rw [zmod_wd 6 (fun x => ((x ^ 2 : ℤ) : ZMod 3))]
    intro x a
    have h : (3 : ZMod 3) = 0 := by decide
    push_cast
    linear_combination (4 * (x : ZMod 3) * a + 12 * (a : ZMod 3) ^ 2) * h
  · rw [zmod_wd 4 (fun x => ((x ^ 2 : ℤ) : ZMod 8))]
    intro x a
    have h : (8 : ZMod 8) = 0 := by decide
    push_cast
    linear_combination ((x : ZMod 8) * a + 2 * (a : ZMod 8) ^ 2) * h
  · rw [zmod_wd 3 (fun x => ((x ^ 2 : ℤ) : ZMod 6))]
    intro h
    exact absurd (h 0 1) (by decide)
  · rw [zmod_wd 4 (fun x => ((x ^ 2 : ℤ) : ZMod 16))]
    intro h
    exact absurd (h 1 1) (by decide)
  · rw [zmod_wd 8 (fun x => ((4 * x : ℤ) : ZMod 6))]
    intro h
    exact absurd (h 0 1) (by decide)
  · intro x a
    refine ⟨by ring, ?_, by omega⟩
    rw [even_iff_two_dvd]
    have : 8 * a * x + 16 * a ^ 2 = 8 * (a * x) + 16 * a ^ 2 := by ring
    rw [this]
    generalize a * x = y
    generalize a ^ 2 = z
    omega

/-! ### Fractions -/

abbrev Pair := {p : ℤ × ℤ // p.2 ≠ 0}

instance fracSetoid : Setoid Pair where
  r p q := p.1.1 * q.1.2 = p.1.2 * q.1.1
  iseqv := by
    refine ⟨fun p => mul_comm _ _, fun {p q} h => ?_, fun {p q r} h₁ h₂ => ?_⟩
    · rw [mul_comm, ← h, mul_comm]
    · apply mul_left_cancel₀ q.2
      linear_combination r.1.2 * h₁ + p.1.2 * h₂

abbrev Frac := Quotient fracSetoid

def fr (a b : ℤ) (hb : b ≠ 0) : Frac := Quotient.mk _ ⟨(a, b), hb⟩

lemma fr_eq {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) : fr a b hb = fr c d hd ↔ a * d = b * c :=
  Quotient.eq

lemma fr_ne_zero {a b : ℤ} (hb : b ≠ 0) : fr a b hb ≠ fr 0 1 one_ne_zero ↔ a ≠ 0 := by
  rw [Ne, fr_eq]; simp

abbrev NZ := {q : Frac // q ≠ fr 0 1 one_ne_zero}

/-- `x.grp.order.well-defined-map.02.solution`. -/
theorem wd_two :
    -- (a)
    (¬ ∃ f : Frac → ℤ, ∀ a b (hb : b ≠ 0), f (fr a b hb) = a) ∧
    (fr 1 2 two_ne_zero = fr 2 4 four_ne_zero ∧ (1 : ℤ) ≠ 2) ∧
    -- (b)
    (∀ a b (hb : b ≠ 0), fr a b hb ≠ fr 0 1 one_ne_zero ↔ a ≠ 0) ∧
    (∃ f : NZ → NZ, ∀ a b (ha : a ≠ 0) (hb : b ≠ 0),
      (f ⟨fr a b hb, (fr_ne_zero hb).mpr ha⟩).val = fr b a ha) ∧
    -- (c)
    (∃ f : Frac → Frac, ∀ a b (hb : b ≠ 0), f (fr a b hb) = fr (a + b) b hb) ∧
    -- (d)
    (¬ ∃ f : Frac → Frac, ∀ a b (hb : b ≠ 0), f (fr a b hb) = fr (a ^ 2) b hb) ∧
    (fr (1 ^ 2) 2 two_ne_zero = fr 1 2 two_ne_zero ∧ fr (2 ^ 2) 4 four_ne_zero = fr 1 1 one_ne_zero ∧
      fr 1 2 two_ne_zero ≠ fr 1 1 one_ne_zero) ∧
    -- (e)
    (∃ f : Frac → Frac, ∀ a b (hb : b ≠ 0), f (fr a b hb) = fr (a ^ 2) (b ^ 2) (pow_ne_zero 2 hb)) := by
  have half : fr 1 2 two_ne_zero = fr 2 4 four_ne_zero := (fr_eq _ _).mpr (by norm_num)
  refine ⟨?_, ⟨half, by norm_num⟩, fun a b hb => fr_ne_zero hb, ?_, ?_, ?_,
    ⟨(fr_eq _ _).mpr (by norm_num), (fr_eq _ _).mpr (by norm_num),
      fun h => absurd ((fr_eq _ _).mp h) (by norm_num)⟩, ?_⟩
  · rintro ⟨f, hf⟩
    have h := congrArg f half
    rw [hf, hf] at h
    exact absurd h (by norm_num)
  · have num : ∀ p : Pair, Quotient.mk fracSetoid p ≠ fr 0 1 one_ne_zero → p.1.1 ≠ 0 :=
      fun p h => (fr_ne_zero p.2).mp h
    let inv : (p : Pair) → Frac := fun p =>
      if h : p.1.1 ≠ 0 then fr p.1.2 p.1.1 h else fr 0 1 one_ne_zero
    have inv_wd : ∀ p q : Pair, p ≈ q → inv p = inv q := by
      intro p q h
      change p.1.1 * q.1.2 = p.1.2 * q.1.1 at h
      have iff : p.1.1 ≠ 0 ↔ q.1.1 ≠ 0 := by
        rw [← fr_ne_zero p.2, ← fr_ne_zero q.2,
          show fr p.1.1 p.1.2 p.2 = fr q.1.1 q.1.2 q.2 from Quotient.sound h]
      by_cases hp : p.1.1 ≠ 0
      · simp only [inv, dite_eq_left hp, dite_eq_left (iff.mp hp)]
        exact (fr_eq _ _).mpr h.symm
      · simp only [inv, dite_eq_right hp, dite_eq_right (mt iff.mpr hp)]
    have nz : ∀ q : Frac, q ≠ fr 0 1 one_ne_zero → Quotient.lift inv inv_wd q ≠ fr 0 1 one_ne_zero := by
      intro q
      induction q using Quotient.inductionOn with
      | h p =>
        intro h
        have hp := num p h
        change inv p ≠ _
        simp only [inv, dite_eq_left hp]
        exact (fr_ne_zero _).mpr p.2
    refine ⟨fun q => ⟨_, nz q.1 q.2⟩, fun a b ha hb => ?_⟩
    change inv ⟨(a, b), hb⟩ = _
    exact dite_eq_left ha
  · refine ⟨Quotient.map (fun p => ⟨(p.1.1 + p.1.2, p.1.2), p.2⟩) (fun p q h => ?_),
      fun a b hb => rfl⟩
    change p.1.1 * q.1.2 = p.1.2 * q.1.1 at h
    change (p.1.1 + p.1.2) * q.1.2 = p.1.2 * (q.1.1 + q.1.2)
    linear_combination h
  · rintro ⟨f, hf⟩
    have h := congrArg f half
    rw [hf, hf, fr_eq] at h
    exact absurd h (by norm_num)
  · refine ⟨Quotient.map (fun p => ⟨(p.1.1 ^ 2, p.1.2 ^ 2), pow_ne_zero 2 p.2⟩) (fun p q h => ?_),
      fun a b hb => rfl⟩
    change p.1.1 * q.1.2 = p.1.2 * q.1.1 at h
    change p.1.1 ^ 2 * q.1.2 ^ 2 = p.1.2 ^ 2 * q.1.1 ^ 2
    rw [← mul_pow, ← mul_pow, h]

/-! ### Squaring and doubling on `ℤ/8` -/

def sq8 (x : ZMod 8) : ZMod 8 := x ^ 2
def dbl8 (x : ZMod 8) : ZMod 8 := 2 * x

/-- `x.grp.order.well-defined-map.03.solution`. -/
theorem wd_three :
    -- (a)
    (Finset.univ.image sq8 = {0, 1, 4}) ∧
    ((List.range 8).map (fun i => sq8 i) = [0, 1, 4, 1, 0, 1, 4, 1]) ∧
    (Finset.univ.filter (fun x => sq8 x = 0) = {0, 4} ∧
      Finset.univ.filter (fun x => sq8 x = 1) = {1, 3, 5, 7} ∧
      Finset.univ.filter (fun x => sq8 x = 4) = {2, 6}) ∧
    (∃ β : Quotient (Setoid.ker sq8) ≃ Set.range sq8,
      ∀ x, (β (Quotient.mk _ x)).val = sq8 x) ∧
    -- (b)
    (Finset.univ.image dbl8 = {0, 2, 4, 6}) ∧
    ((List.range 8).map (fun i => dbl8 i) = [0, 2, 4, 6, 0, 2, 4, 6]) ∧
    (Finset.univ.filter (fun x => dbl8 x = 0) = {0, 4} ∧
      Finset.univ.filter (fun x => dbl8 x = 2) = {1, 5} ∧
      Finset.univ.filter (fun x => dbl8 x = 4) = {2, 6} ∧
      Finset.univ.filter (fun x => dbl8 x = 6) = {3, 7}) ∧
    (∃ β : Quotient (Setoid.ker dbl8) ≃ Set.range dbl8,
      ∀ x, (β (Quotient.mk _ x)).val = dbl8 x) ∧
    -- (c)
    (∀ x y, dbl8 (x + y) = dbl8 x + dbl8 y) ∧
    (∀ x, dbl8 x = 0 ↔ x ∈ ({0, 4} : Finset (ZMod 8))) ∧
    (∀ a, Finset.univ.filter (fun x => dbl8 x = dbl8 a) =
        ({0, 4} : Finset (ZMod 8)).image (a + ·) ∧
      (Finset.univ.filter (fun x => dbl8 x = dbl8 a)).card = 2) ∧
    (sq8 (1 + 1) = 4 ∧ sq8 1 + sq8 1 = 2 ∧ sq8 (1 + 1) ≠ sq8 1 + sq8 1) ∧
    -- the general fact
    (∀ (G K : Type) [Group G] [Group K] (φ : G →* K) (a x : G), φ x = φ a ↔ a⁻¹ * x ∈ φ.ker) := by
  refine ⟨by decide, by decide, by decide,
    ⟨Setoid.quotientKerEquivRange sq8, fun _ => rfl⟩, by decide, by decide, by decide,
    ⟨Setoid.quotientKerEquivRange dbl8, fun _ => rfl⟩, by decide, by decide, by decide,
    by decide, fun G K _ _ φ a x => ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]

/-- `x.grp.order.well-defined-map.04.solution`. -/
theorem wd_four {M : Type*} [Mul M] (r : M → M → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (left : ∀ a b c, r b c → r (a * b) (a * c))
    (right : ∀ a b c, r a b → r (a * c) (b * c))
    (x x' y y' : M) (hx : r x x') (hy : r y y') :
    r (x * y) (x' * y) ∧ r (x' * y) (x' * y') ∧ r (x * y) (x' * y') ∧
    (r (x * y) (x * y') ∧ r (x * y') (x' * y')) :=
  ⟨right _ _ _ hx, left _ _ _ hy, trans _ _ _ (right _ _ _ hx) (left _ _ _ hy),
    left _ _ _ hy, right _ _ _ hx⟩

/-! ### Class functions -/

lemma class_wd {G α : Type*} [Group G] (g : G → α) :
    (∃ f : ConjClasses G → α, ∀ x, f (ConjClasses.mk x) = g x) ↔
      ∀ c x, g (c * x * c⁻¹) = g x := by
  constructor
  · rintro ⟨f, hf⟩ c x
    rw [← hf, ← hf]
    congr 1
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c⁻¹, by group⟩)
  · intro h
    refine ⟨Quotient.lift g (fun a b hab => ?_), fun _ => rfl⟩
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact (h c a).symm

lemma conj_formPerm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    ∀ l : List α, σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    have ih := conj_formPerm σ (b :: l)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons, ← ih,
      Equiv.swap_apply_apply]
    group

noncomputable def diag12 : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by simp [Matrix.det_fin_two])
noncomputable def swapM : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

/-- `x.grp.order.well-defined-map.05.solution`. -/
theorem wd_five :
    -- (a)
    (∀ (G : Type) [Group G] (g x : G), (∀ k : ℕ, (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹ ∧
        ((g * x * g⁻¹) ^ k = 1 ↔ x ^ k = 1)) ∧ orderOf (g * x * g⁻¹) = orderOf x) ∧
    (∀ (G : Type) [Group G], ∃ f : ConjClasses G → ℕ, ∀ x, f (ConjClasses.mk x) = orderOf x) ∧
    -- (b)
    (∀ n : ℕ, ∀ σ : Equiv.Perm (Fin n), ∀ l : List (Fin n),
      σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm) ∧
    (∀ n : ℕ, ∃ f : ConjClasses (Equiv.Perm (Fin n)) → Multiset ℕ,
      ∀ x, f (ConjClasses.mk x) = x.cycleType) ∧
    -- (c)
    (∀ n : ℕ, ∀ σ x : Equiv.Perm (Fin n), ∀ a, (σ * x * σ⁻¹) (σ a) = σ a ↔ x a = a) ∧
    (∀ n : ℕ, ∃ f : ConjClasses (Equiv.Perm (Fin n)) → ℕ,
      ∀ x, f (ConjClasses.mk x) = (Finset.univ.filter (fun a => x a = a)).card) ∧
    -- (d)
    (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).trace = (B * A).trace) ∧
    (∃ f : ConjClasses (Matrix.GeneralLinearGroup (Fin 2) ℝ) → ℝ,
      ∀ A, f (ConjClasses.mk A) = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    -- (e)
    (∃ f : ConjClasses (Matrix.GeneralLinearGroup (Fin 2) ℝ) → ℝ,
      ∀ A, f (ConjClasses.mk A) = Matrix.det (A : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    -- (f)
    (¬ ∃ f : ConjClasses (Matrix.GeneralLinearGroup (Fin 2) ℝ) → ℝ,
      ∀ A, f (ConjClasses.mk A) = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ∧
    (swapM⁻¹ = swapM ∧
      ((swapM * diag12 * swapM⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1] ∧
      (diag12 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1) := by
  have ord : ∀ (G : Type) [Group G] (g x : G), orderOf (g * x * g⁻¹) = orderOf x := by
    intro G _ g x
    exact (MulAut.conj g).orderOf_eq x
  have inv : swapM⁻¹ = swapM := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    change !![(0 : ℝ), 1; 1, 0] * !![0, 1; 1, 0] = 1
    simp [Matrix.one_fin_two]
  have val : ((swapM * diag12 * swapM⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1] := by
    rw [inv]
    change !![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, 2] * !![0, 1; 1, 0] = _
    simp
  refine ⟨fun G _ g x => ⟨fun k => ⟨conj_pow, ?_⟩, ord G g x⟩,
    fun G _ => (class_wd _).mpr (ord G), fun n => conj_formPerm,
    fun n => (class_wd _).mpr (fun c x => Equiv.Perm.cycleType_conj),
    fun n σ x a => by simp, fun n => (class_wd _).mpr (fun c x => ?_),
    Matrix.trace_mul_comm, (class_wd _).mpr (fun c x => ?_), (class_wd _).mpr (fun c x => ?_),
    ?_, inv, val, rfl⟩
  · rw [conj_pow, conj_eq_one_iff]
  · have e : Finset.univ.filter (fun a => (c * x * c⁻¹) a = a) =
        (Finset.univ.filter (fun a => x a = a)).map c.toEmbedding := by
      ext a
      rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      exact c.eq_symm_apply.symm
    rw [e, Finset.card_map]
  · rw [Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  · rw [Units.val_mul, Units.val_mul]
    exact Matrix.det_units_conj _ _
  · rw [class_wd]
    intro h
    have h1 := h swapM diag12
    rw [val] at h1
    change (2 : ℝ) = 1 at h1
    norm_num at h1

/-! ### Multiplication by `k` from `ℤ/m` to `ℤ/n` -/

lemma mulk_wd (m n : ℕ) (k : ℤ) :
    (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) ↔ (n : ℤ) ∣ k * m := by
  rw [zmod_wd m (fun x => ((k * x : ℤ) : ZMod n)), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    simpa using h 0 1
  · intro h x a
    push_cast at h ⊢
    linear_combination (a : ZMod n) * h

/-- `x.grp.order.well-defined-map.06.solution`. -/
theorem wd_six (m n : ℕ) [NeZero m] [NeZero n] :
    -- (a)
    (∀ k : ℤ, (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) ↔
      (n : ℤ) ∣ k * m) ∧
    -- (b)
    (∀ (k k' : ℤ) (f f' : ZMod m → ZMod n), (∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) →
      (∀ x : ℤ, f' x = ((k' * x : ℤ) : ZMod n)) → (f = f' ↔ (k : ZMod n) = k')) ∧
    Nat.card {f : ZMod m → ZMod n // ∃ k : ℤ, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)} =
      Nat.gcd m n ∧
    -- (c)
    (∀ h : ZMod m →+ ZMod n, ∃ k : ℤ, ∀ x : ℤ, h x = ((k * x : ℤ) : ZMod n)) ∧
    (∀ (k : ℤ) (f : ZMod m → ZMod n), (∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) →
      ∀ a b, f (a + b) = f a + f b) ∧
    Nat.card (ZMod m →+ ZMod n) = Nat.gcd m n := by
  have same : ∀ (k k' : ℤ) (f f' : ZMod m → ZMod n), (∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) →
      (∀ x : ℤ, f' x = ((k' * x : ℤ) : ZMod n)) → (f = f' ↔ (k : ZMod n) = k') := by
    intro k k' f f' hf hf'
    constructor
    · intro h
      have := (hf 1).symm.trans ((congrFun h _).trans (hf' 1))
      simpa using this
    · intro h
      funext c
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective c
      rw [hf, hf']
      push_cast
      rw [h]
  have hom : ∀ (k : ℤ) (f : ZMod m → ZMod n), (∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)) →
      ∀ a b, f (a + b) = f a + f b := by
    intro k f hf a b
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    rw [← Int.cast_add, hf, hf, hf]
    push_cast
    ring
  have every : ∀ h : ZMod m →+ ZMod n, ∃ k : ℤ, ∀ x : ℤ, h x = ((k * x : ℤ) : ZMod n) := by
    intro h
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (h 1)
    refine ⟨k, fun x => ?_⟩
    rw [← zsmul_one x, map_zsmul, ← hk, zsmul_eq_mul]
    push_cast
    ring
  have cnt : Nat.card {f : ZMod m → ZMod n // ∃ k : ℤ, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)} =
      Nat.gcd m n := by
    have crit : ∀ k : ℤ, (n : ℤ) ∣ k * m ↔ (m : ℕ) • (k : ZMod n) = 0 := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [mul_comm]
    let K := (powMonoidHom (α := Multiplicative (ZMod n)) m).ker
    have memK : ∀ c : ZMod n, Multiplicative.ofAdd c ∈ K ↔ m • c = 0 := fun c => Iff.rfl
    have ex : ∀ c : K, ∃ f : ZMod m → ZMod n, ∀ x : ℤ,
        f x = ((((Multiplicative.toAdd c.1).val : ℤ) * x : ℤ) : ZMod n) := by
      intro c
      rw [mulk_wd, crit]
      have h := (memK (Multiplicative.toAdd c.1)).mp c.2
      simpa using h
    have val : ∀ c : ZMod n, (((c.val : ℤ)) : ZMod n) = c := by
      intro c; simp
    let F : K → {f : ZMod m → ZMod n // ∃ k : ℤ, ∀ x : ℤ, f x = ((k * x : ℤ) : ZMod n)} :=
      fun c => ⟨(ex c).choose, _, (ex c).choose_spec⟩
    have bij : Function.Bijective F := by
      constructor
      · intro c d h
        have h' : (ex c).choose = (ex d).choose := congrArg Subtype.val h
        have := (same _ _ _ _ (ex c).choose_spec (ex d).choose_spec).mp h'
        rw [val, val] at this
        exact Subtype.ext (Multiplicative.toAdd.injective this)
      · rintro ⟨f, k, hf⟩
        have hk : (n : ℤ) ∣ k * m := (mulk_wd m n k).mp ⟨f, hf⟩
        let c : K := ⟨Multiplicative.ofAdd (k : ZMod n), (memK _).mpr ((crit k).mp hk)⟩
        refine ⟨c, Subtype.ext ((same _ k _ _ (ex c).choose_spec hf).mpr ?_)⟩
        rw [val]
        rfl
    rw [← Nat.card_congr (Equiv.ofBijective F bij)]
    change Nat.card (powMonoidHom (α := Multiplicative (ZMod n)) m).ker = _
    rw [IsCyclic.card_powMonoidHom_ker]
    change Nat.gcd (Nat.card (ZMod n)) m = _
    rw [Nat.card_zmod, Nat.gcd_comm]
  refine ⟨mulk_wd m n, same, cnt, every, hom, ?_⟩
  rw [← cnt]
  exact Nat.card_congr
    { toFun := fun h => ⟨h, every h⟩
      invFun := fun f => AddMonoidHom.mk' f.1 (by
        obtain ⟨k, hk⟩ := f.2
        exact hom k _ hk)
      left_inv := fun h => by ext; rfl
      right_inv := fun f => rfl }

/-! ### Rules on left cosets -/

lemma coset_wd {G T : Type*} [Group G] (H : Subgroup G) (R : G → T) :
    (∃ f : G ⧸ H → T, ∀ g : G, f g = R g) ↔ ∀ g, ∀ h ∈ H, R (g * h) = R g := by
  constructor
  · rintro ⟨f, hf⟩ g h hh
    rw [← hf, ← hf, QuotientGroup.mk_mul_of_mem g hh]
  · intro w
    refine ⟨Quotient.lift R (fun a b hab => ?_), fun _ => rfl⟩
    have := w a _ (QuotientGroup.leftRel_apply.mp hab)
    rw [mul_inv_cancel_left] at this
    exact this.symm

abbrev RC {G : Type*} [Group G] (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)
abbrev rc {G : Type*} [Group G] (H : Subgroup G) (g : G) : RC H := Quotient.mk _ g

lemma rc_eq {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    rc H a = rc H b ↔ b * a⁻¹ ∈ H :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

/-! The infinite example in (f). -/

def Dy (b : ℚ) : Prop := ∃ (m : ℤ) (k : ℕ), b = m / 2 ^ k

lemma Dy_add {a b : ℚ} (ha : Dy a) (hb : Dy b) : Dy (a + b) := by
  obtain ⟨m, k, rfl⟩ := ha
  obtain ⟨n, l, rfl⟩ := hb
  refine ⟨m * 2 ^ l + n * 2 ^ k, k + l, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

lemma Dy_neg {a : ℚ} (ha : Dy a) : Dy (-a) := by
  obtain ⟨m, k, rfl⟩ := ha
  exact ⟨-m, k, by push_cast; ring⟩

lemma Dy_scale {b : ℚ} (a : ℤ) (hb : Dy b) : Dy ((2 : ℚ) ^ a * b) := by
  obtain ⟨m, k, rfl⟩ := hb
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, a = (p : ℤ) - q := ⟨a.toNat, (-a).toNat, by omega⟩
  refine ⟨m * 2 ^ p, q + k, ?_⟩
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  push_cast
  rw [pow_add]
  field_simp

def Aff : Subgroup (Equiv.Perm ℚ) where
  carrier := {f | ∃ (a : ℤ) (b : ℚ), Dy b ∧ ∀ t, f t = 2 ^ a * t + b}
  one_mem' := ⟨0, 0, ⟨0, 0, by simp⟩, by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, hb, hf⟩ ⟨c, d, hd, hg⟩
    refine ⟨a + c, 2 ^ a * d + b, Dy_add (Dy_scale a hd) hb, fun t => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, hg, zpow_add₀ two_ne_zero]
    ring
  inv_mem' := by
    rintro f ⟨a, b, hb, hf⟩
    refine ⟨-a, -(2 ^ (-a) * b), Dy_neg (Dy_scale _ hb), fun t => ?_⟩
    apply f.injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hf, zpow_neg]
    have : (2 : ℚ) ^ a ≠ 0 := zpow_ne_zero _ two_ne_zero
    field_simp
    ring

def Tr : Subgroup Aff where
  carrier := {f | ∃ j : ℤ, ∀ t, f.1 t = t + j}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨i, hf⟩ ⟨j, hg⟩
    refine ⟨i + j, fun t => ?_⟩
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hf, hg]
    push_cast; ring
  inv_mem' := by
    rintro f ⟨i, hf⟩
    refine ⟨-i, fun t => ?_⟩
    apply f.1.injective
    rw [Subgroup.coe_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hf]
    push_cast; ring

def half : Aff :=
  ⟨Equiv.mulLeft₀ (1 / 2 : ℚ) (by norm_num), -1, 0, ⟨0, 0, by simp⟩, fun t => by
    simp [zpow_neg]⟩

def shift (j : ℤ) : Aff :=
  ⟨Equiv.addRight (j : ℚ), 0, j, ⟨j, 0, by simp⟩, fun t => by simp⟩

lemma conj_half (h : Aff) (j : ℤ) (hh : ∀ t, h.1 t = t + j) (t : ℚ) :
    (half⁻¹ * h * half).1 t = t + 2 * j := by
  change half.1.symm (h.1 (half.1 t)) = _
  rw [hh, Equiv.symm_apply_eq]
  change (1 / 2 : ℚ) * t + j = 1 / 2 * (t + 2 * j)
  ring

lemma example_f :
    (∀ h ∈ Tr, half⁻¹ * h * half ∈ Tr) ∧
    (∀ f : Aff, (∃ h ∈ Tr, f = half⁻¹ * h * half) ↔ ∃ j : ℤ, ∀ t, f.1 t = t + 2 * j) ∧
    (shift 1 ∈ Tr ∧ ¬ ∃ h ∈ Tr, shift 1 = half⁻¹ * h * half) ∧
    half ∉ Subgroup.normalizer (Tr : Set Aff) := by
  have part : ∀ f : Aff, (∃ h ∈ Tr, f = half⁻¹ * h * half) ↔ ∃ j : ℤ, ∀ t, f.1 t = t + 2 * j := by
    intro f
    constructor
    · rintro ⟨h, ⟨j, hj⟩, rfl⟩
      exact ⟨j, conj_half h j hj⟩
    · rintro ⟨j, hj⟩
      have hs : ∀ t, (shift j).1 t = t + j := fun t => rfl
      refine ⟨shift j, ⟨j, hs⟩, ?_⟩
      apply Subtype.ext
      ext t
      rw [hj, conj_half _ _ hs]
  have one : shift 1 ∈ Tr := ⟨1, fun t => rfl⟩
  have no : ¬ ∃ h ∈ Tr, shift 1 = half⁻¹ * h * half := by
    rw [part]
    rintro ⟨j, hj⟩
    have h := hj 0
    change (0 : ℚ) + ((1 : ℤ) : ℚ) = 0 + 2 * (j : ℚ) at h
    rw [zero_add, zero_add] at h
    have : (1 : ℤ) = 2 * j := by exact_mod_cast h
    omega
  refine ⟨fun h ⟨j, hj⟩ => ⟨2 * j, fun t => ?_⟩, part, ⟨one, no⟩, fun hn => ?_⟩
  · rw [conj_half h j hj]; push_cast; ring
  · have := (Subgroup.mem_normalizer_iff.mp (inv_mem hn) (shift 1)).mp one
    rw [inv_inv] at this
    have e : shift 1 = half⁻¹ * (half * shift 1 * half⁻¹) * half := by group
    exact no ⟨half * shift 1 * half⁻¹, by
      have := (Subgroup.mem_normalizer_iff.mp hn (shift 1)).mp one
      exact this, e⟩

abbrev S3 := Equiv.Perm (Fin 3)
def H12 : Subgroup S3 where
  carrier := {p | p = 1 ∨ p = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (Equiv.swap_mul_self _ _)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Equiv.swap_inv _ _)

instance : DecidablePred (· ∈ H12) := fun p =>
  inferInstanceAs (Decidable (p = 1 ∨ p = Equiv.swap 0 1))

lemma H12_not_normal : ¬ H12.Normal := by
  intro h
  have := h.conj_mem (Equiv.swap 0 1) (Or.inr rfl) (Equiv.swap 1 2)
  exact absurd this (by decide)

/-- `x.grp.order.well-defined-map.07.solution`. -/
theorem wd_seven :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (x : G),
      -- (a)
      ((∃ f : G ⧸ H → RC H, ∀ g : G, f g = rc H g) ↔ H.Normal) ∧
      -- (b)
      (∃ e : G ⧸ H ≃ RC H, ∀ g : G, e g = rc H g⁻¹) ∧
      -- (c)
      ((∃ f : G ⧸ H → G ⧸ K, ∀ g : G, f g = (g : G ⧸ K)) ↔ H ≤ K) ∧
      -- (d)
      ((∃ f : G ⧸ H → G ⧸ H, ∀ g : G, f g = ((g⁻¹ : G) : G ⧸ H)) ↔ H.Normal) ∧
      -- (e)
      (∃ f : G ⧸ H → G ⧸ H, (∀ g : G, f g = ((x * g : G) : G ⧸ H)) ∧ ∀ q, f q = x • q) ∧
      -- (f)
      ((∃ f : G ⧸ H → G ⧸ H, ∀ g : G, f g = ((g * x : G) : G ⧸ H)) ↔ ∀ h ∈ H, x⁻¹ * h * x ∈ H) ∧
      ((H : Set G).Finite →
        ((∀ h ∈ H, x⁻¹ * h * x ∈ H) ↔ x ∈ Subgroup.normalizer (H : Set G))) ∧
      -- (g)
      (∃ f : G ⧸ H → Subgroup G, (∀ g : G, f g = H.map (MulAut.conj g).toMonoidHom) ∧
        (∀ g g' : G, f g = f g' ↔ g⁻¹ * g' ∈ Subgroup.normalizer (H : Set G)) ∧
        (Function.Injective f ↔ Subgroup.normalizer (H : Set G) = H)) ∧
      (∃ e : G ⧸ Subgroup.normalizer (H : Set G) ≃
          {B : Subgroup G // ∃ g : G, B = H.map (MulAut.conj g).toMonoidHom},
        ∀ g : G, (e g).val = H.map (MulAut.conj g).toMonoidHom) ∧
      Nat.card {B : Subgroup G // ∃ g : G, B = H.map (MulAut.conj g).toMonoidHom} =
        (Subgroup.normalizer (H : Set G)).index) ∧
    -- the false verdicts have witnesses
    (¬ H12.Normal ∧ ¬ (⊤ : Subgroup S3) ≤ ⊥ ∧
      ¬ ∀ h ∈ H12, (Equiv.swap 1 2 : S3)⁻¹ * h * Equiv.swap 1 2 ∈ H12) ∧
    -- the computation in (d): (13) is swap 0 2, (123) is finRotate 3
    (((Equiv.swap 0 2 : S3) : S3 ⧸ H12) = (finRotate 3 : S3) ∧
      (((Equiv.swap 0 2 : S3)⁻¹ : S3) : S3 ⧸ H12) = (Equiv.swap 0 2 : S3) ∧
      (((finRotate 3 : S3)⁻¹ : S3) : S3 ⧸ H12) = (Equiv.swap 1 2 : S3) ∧
      ((Equiv.swap 0 2 : S3) : S3 ⧸ H12) ≠ (Equiv.swap 1 2 : S3)) ∧
    -- the infinite example in (f)
    ((∀ h ∈ Tr, half⁻¹ * h * half ∈ Tr) ∧
      (∀ f : Aff, (∃ h ∈ Tr, f = half⁻¹ * h * half) ↔ ∃ j : ℤ, ∀ t, f.1 t = t + 2 * j) ∧
      (shift 1 ∈ Tr ∧ ¬ ∃ h ∈ Tr, shift 1 = half⁻¹ * h * half) ∧
      half ∉ Subgroup.normalizer (Tr : Set Aff) ∧
      ∃ f : Aff ⧸ Tr → Aff ⧸ Tr, ∀ g : Aff, f g = ((g * half : Aff) : Aff ⧸ Tr)) := by
  have fw : ∀ (G : Type) [Group G] (H : Subgroup G) (x : G),
      (∃ f : G ⧸ H → G ⧸ H, ∀ g : G, f g = ((g * x : G) : G ⧸ H)) ↔ ∀ h ∈ H, x⁻¹ * h * x ∈ H := by
    intro G _ H x
    rw [coset_wd H (fun g => ((g * x : G) : G ⧸ H))]
    have key : ∀ g h : G, (((g * h * x : G)) : G ⧸ H) = ((g * x : G) : G ⧸ H) ↔
        x⁻¹ * h * x ∈ H := by
      intro g h
      rw [eq_comm, QuotientGroup.eq]
      simp [mul_assoc]
    exact ⟨fun w h hh => (key 1 h).mp (w 1 h hh), fun w g h hh => (key g h).mpr (w h hh)⟩
  refine ⟨?_, ⟨H12_not_normal, fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · intro G _ H K x
    set N := Subgroup.normalizer (H : Set G) with hN
    have cmem : ∀ (g y : G), y ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ H := by
      intro g y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [mul_assoc] using hz
      · intro h
        exact ⟨_, h, by simp [mul_assoc]⟩
    have ceq : ∀ g g' : G, H.map (MulAut.conj g).toMonoidHom = H.map (MulAut.conj g').toMonoidHom ↔
        g⁻¹ * g' ∈ N := by
      intro g g'
      rw [hN, Subgroup.mem_normalizer_iff]
      constructor
      · intro e h
        have := SetLike.ext_iff.mp e (g' * h * g'⁻¹)
        rw [cmem, cmem] at this
        have e1 : g'⁻¹ * (g' * h * g'⁻¹) * g' = h := by group
        have e2 : g⁻¹ * (g' * h * g'⁻¹) * g = g⁻¹ * g' * h * (g⁻¹ * g')⁻¹ := by group
        rw [e1, e2] at this
        exact this.symm
      · intro w
        ext y
        rw [cmem, cmem]
        have := w (g'⁻¹ * y * g')
        have e : g⁻¹ * g' * (g'⁻¹ * y * g') * (g⁻¹ * g')⁻¹ = g⁻¹ * y * g := by group
        rw [e] at this
        exact this.symm
    have nrm : H.Normal ↔ ∀ g, ∀ h ∈ H, g * h * g⁻¹ ∈ H :=
      ⟨fun n g h hh => n.conj_mem h hh g, fun w => ⟨fun h hh g => w g h hh⟩⟩
    have fa : (∃ f : G ⧸ H → RC H, ∀ g : G, f g = rc H g) ↔ H.Normal := by
      rw [coset_wd H (rc H), nrm]
      have key : ∀ g h : G, rc H (g * h) = rc H g ↔ g * h⁻¹ * g⁻¹ ∈ H := by
        intro g h
        rw [rc_eq, mul_inv_rev, ← mul_assoc]
      constructor
      · intro w g h hh
        simpa using (key g h⁻¹).mp (w g _ (inv_mem hh))
      · intro w g h hh
        exact (key g h).mpr (w g _ (inv_mem hh))
    have fd : (∃ f : G ⧸ H → G ⧸ H, ∀ g : G, f g = ((g⁻¹ : G) : G ⧸ H)) ↔ H.Normal := by
      rw [coset_wd H (fun g => ((g⁻¹ : G) : G ⧸ H)), nrm]
      have key : ∀ g h : G, (((g * h)⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H) ↔
          g * h * g⁻¹ ∈ H := by
        intro g h
        rw [QuotientGroup.eq, inv_inv]
      exact ⟨fun w g h hh => (key g h).mp (w g h hh), fun w g h hh => (key g h).mpr (w g h hh)⟩
    have fc : (∃ f : G ⧸ H → G ⧸ K, ∀ g : G, f g = (g : G ⧸ K)) ↔ H ≤ K := by
      rw [coset_wd H (fun g => (g : G ⧸ K))]
      constructor
      · intro w h hh
        have := (w 1 h hh).symm
        rw [QuotientGroup.eq] at this
        simpa using this
      · intro w g h hh
        exact QuotientGroup.mk_mul_of_mem g (w hh)
    have rr : ∀ a b : G, QuotientGroup.leftRel H a b → QuotientGroup.rightRel H a⁻¹ b⁻¹ := by
      intro a b h
      rw [QuotientGroup.leftRel_apply] at h
      rw [QuotientGroup.rightRel_apply, inv_inv]
      simpa using inv_mem h
    have rl : ∀ a b : G, QuotientGroup.rightRel H a b → QuotientGroup.leftRel H a⁻¹ b⁻¹ := by
      intro a b h
      rw [QuotientGroup.rightRel_apply] at h
      rw [QuotientGroup.leftRel_apply, inv_inv]
      simpa using inv_mem h
    let eb : G ⧸ H ≃ RC H :=
      { toFun := Quotient.map (fun g => g⁻¹) rr
        invFun := Quotient.map (fun g => g⁻¹) rl
        left_inv := fun q => by
          induction q using Quotient.inductionOn with
          | h a => exact congrArg (Quotient.mk _) (inv_inv a)
        right_inv := fun q => by
          induction q using Quotient.inductionOn with
          | h a => exact congrArg (Quotient.mk _) (inv_inv a) }
    have gw : ∃ f : G ⧸ H → Subgroup G, ∀ g : G, f g = H.map (MulAut.conj g).toMonoidHom := by
      rw [coset_wd H (fun g => H.map (MulAut.conj g).toMonoidHom)]
      intro g h hh
      rw [ceq]
      have : (g * h)⁻¹ * g = h⁻¹ := by group
      rw [this]
      exact inv_mem (Subgroup.le_normalizer hh)
    have nw : ∃ f : G ⧸ N → Subgroup G, ∀ g : G, f g = H.map (MulAut.conj g).toMonoidHom := by
      rw [coset_wd N (fun g => H.map (MulAut.conj g).toMonoidHom)]
      intro g h hh
      rw [ceq]
      have : (g * h)⁻¹ * g = h⁻¹ := by group
      rw [this]
      exact inv_mem hh
    obtain ⟨fg, hfg⟩ := gw
    obtain ⟨fn, hfn⟩ := nw
    have en : ∃ e : G ⧸ N ≃ {B : Subgroup G // ∃ g : G, B = H.map (MulAut.conj g).toMonoidHom},
        ∀ g : G, (e g).val = H.map (MulAut.conj g).toMonoidHom := by
      let F : G ⧸ N → {B : Subgroup G // ∃ g : G, B = H.map (MulAut.conj g).toMonoidHom} :=
        fun q => ⟨fn q, by
          induction q using QuotientGroup.induction_on with
          | H g => exact ⟨g, hfn g⟩⟩
      have bij : Function.Bijective F := by
        constructor
        · intro p q h
          induction p using QuotientGroup.induction_on with
          | H a =>
            induction q using QuotientGroup.induction_on with
            | H b =>
              have h' : fn a = fn b := congrArg Subtype.val h
              rw [hfn, hfn, ceq] at h'
              exact QuotientGroup.eq.mpr h'
        · rintro ⟨B, g, rfl⟩
          exact ⟨g, Subtype.ext (hfn g)⟩
      exact ⟨Equiv.ofBijective F bij, hfn⟩
    refine ⟨fa, ⟨eb, fun g => rfl⟩, fc, fd, ⟨fun q => x • q, fun g => rfl, fun _ => rfl⟩,
      fw G H x, fun fin => ?_, ⟨fg, hfg, fun g g' => by rw [hfg, hfg, ceq], ?_⟩, en, ?_⟩
    · constructor
      · intro w
        have key : H.map (MulAut.conj x⁻¹).toMonoidHom = H := by
          have le : H.map (MulAut.conj x⁻¹).toMonoidHom ≤ H := by
            intro y hy
            rw [cmem, inv_inv] at hy
            have := w _ hy
            simpa [mul_assoc] using this
          apply le_antisymm le
          intro h hh
          rw [cmem, inv_inv]
          have hinj : Set.InjOn (fun h => x⁻¹ * h * x) (H : Set G) :=
            fun a _ b _ e => mul_left_cancel (mul_right_cancel e)
          have maps : Set.MapsTo (fun h => x⁻¹ * h * x) (H : Set G) H := fun a ha => w a ha
          obtain ⟨z, hz, e⟩ := (fin.injOn_iff_bijOn_of_mapsTo maps |>.mp hinj).surjOn hh
          have : x * h * x⁻¹ = z := by
            simp only at e
            rw [← e]; group
          rw [this]; exact hz
        rw [hN, Subgroup.mem_normalizer_iff]
        intro h
        have := SetLike.ext_iff.mp key h
        rw [cmem, inv_inv] at this
        exact this.symm
      · intro hx h hh
        have := (Subgroup.mem_normalizer_iff.mp (inv_mem hx) h).mp hh
        simpa using this
    · have inj : Function.Injective fg ↔ ∀ g g' : G, g⁻¹ * g' ∈ N → g⁻¹ * g' ∈ H := by
        constructor
        · intro h g g' m
          rw [← ceq, ← hfg, ← hfg] at m
          exact QuotientGroup.eq.mp (h m)
        · intro w p q h
          induction p using QuotientGroup.induction_on with
          | H a =>
            induction q using QuotientGroup.induction_on with
            | H b =>
              rw [hfg, hfg, ceq] at h
              exact QuotientGroup.eq.mpr (w a b h)
      rw [inj]
      constructor
      · intro w
        refine le_antisymm (fun y hy => ?_) Subgroup.le_normalizer
        simpa using w 1 y (by simpa using hy)
      · intro e g g' m
        rwa [e] at m
    · obtain ⟨e, _⟩ := en
      exact (Nat.card_congr e).symm
  · have := h (Subgroup.mem_top (Equiv.swap (0 : Fin 3) 1))
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)
  · exact absurd (h (Equiv.swap 0 1) (Or.inr rfl)) (by decide)
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [Ne, QuotientGroup.eq]
    all_goals decide
  · obtain ⟨a, b, c, d⟩ := example_f
    exact ⟨a, b, c, d, (fw Aff Tr half).mpr a⟩

end Arche.Lessons.Sol.L2.B33
