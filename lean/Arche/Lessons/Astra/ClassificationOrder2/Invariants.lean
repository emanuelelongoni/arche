import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal

namespace Arche.Lessons.Astra.ClassificationOrder2.Invariants
open Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal Subgroup

variable {G : Type*} [Group G] {m : ℕ} {a : G}

/-- Among exponents below m precisely the multiples of m/gcd(s,m)
annihilate the s-th power. The final multiplier c may be 1 or b. -/
private lemma countPowers [Finite G] (ha : orderOf a = m) (s : ℕ) (c : G)
    (P : G → Prop) (h : ∀ x, P x ↔ ∃ i : Fin m, x = a^i.val * c ∧ (a^s)^i.val = 1) :
    Nat.card {x : G // P x} = Nat.gcd s m := by
  let d := orderOf (a^s)
  have pos : 0 < d := orderOf_pos _
  have dm : d * Nat.gcd s m = m := by
    unfold d
    rw [orderOf_pow, ha, Nat.gcd_comm s, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have small (j : Fin (Nat.gcd s m)) : d * j.val < m :=
    (Nat.mul_lt_mul_of_pos_left j.isLt pos).trans_eq dm
  let f : Fin (Nat.gcd s m) → {x : G // P x} := fun j =>
    ⟨a^(d*j.val) * c, (h _).mpr ⟨⟨_,small j⟩,rfl,orderOf_dvd_iff_pow_eq_one.mp
      (dvd_mul_right d j.val)⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have eq : a^(d*i.val) = a^(d*j.val) := mul_right_cancel (congrArg Subtype.val e)
      exact Fin.ext (Nat.mul_left_cancel pos (pow_injOn_Iio_orderOf
        (ha.symm ▸ small i) (ha.symm ▸ small j) eq))
    · rintro ⟨x,hx⟩
      obtain ⟨i,rfl,hi⟩ := (h _).mp hx
      obtain ⟨j,hj⟩ := orderOf_dvd_of_pow_eq_one hi
      have lt : d*j < d*Nat.gcd s m := by rw [dm, ← show i.val = d*j from hj]; exact i.isLt
      refine ⟨⟨j,lt_of_mul_lt_mul_left lt (Nat.zero_le _)⟩,Subtype.ext ?_⟩
      change a^(d*j) * c = a^i.val * c
      rw [hj]
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin _)

theorem counts {G : Type*} [Group G] {m t : ℕ} {a b : G} (hm : 3 ≤ m) (ho : Odd m)
    (ht : t < m) (hG : Nat.card G = 2 * m) (ha : orderOf a = m) (hb : orderOf b = 2)
    (hc : b*a*b⁻¹ = a^t) :
    Nat.card (Subgroup.center G) = (if t = 1 then 2*m else Nat.gcd (t-1) m) ∧
    Nat.card {x : G // orderOf x = 2} = Nat.gcd (t+1) m := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hd : Disjoint (zpowers a) (zpowers b) := disjoint_of_coprime_natCard (by
    rw [Nat.card_zpowers,Nat.card_zpowers,ha,hb]; exact ho.coprime_two_right)
  have forms (x : G) : ∃ i : Fin m, x = a^i.val ∨ x = a^i.val*b := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (normal_form ho.pos two_pos (hG.trans (Nat.mul_comm _ _)) ha hb hd).2 x
    refine ⟨i,?_⟩
    fin_cases j <;> simp [word]
  have comm (z : G) : z ∈ center G ↔ a*z = z*a ∧ b*z = z*b := by
    rw [mem_center_iff]
    refine ⟨fun h => ⟨h a,h b⟩,fun h x => ?_⟩
    obtain ⟨i,rfl|rfl⟩ := forms x
    · exact (Commute.pow_left h.1 _).eq
    · exact ((Commute.pow_left h.1 _).mul_left h.2).eq
  have mov (i : ℕ) : b * a^i = (a^i)^t * b := by
    rw [← pow_mul, Nat.mul_comm i, pow_mul, ← hc, conj_pow, inv_mul_cancel_right]
  have twist : b*a = a*b ↔ t = 1 := by
    rw [← mul_inv_eq_iff_eq_mul, hc]
    exact ⟨fun e => pow_injOn_Iio_orderOf (ha.symm ▸ ht)
      (show 1 < orderOf a by omega) (e.trans (pow_one a).symm), fun h => by rw [h,pow_one]⟩
  have tp : 0 < t := by
    by_contra! h
    have eq : a = 1 := (conj_eq_one_iff.mp (hc.trans (by rw [show t = 0 by omega,pow_zero])))
    rw [eq,orderOf_one] at ha
    omega
  constructor
  · split_ifs with h
    · have top : center G = ⊤ := by
        apply eq_top_iff.mpr
        intro x _
        obtain ⟨i,rfl|rfl⟩ := forms x
        · exact (comm _).mpr ⟨(Commute.refl a).pow_right _, (Commute.pow_right (twist.mpr h) _)⟩
        · exact (comm _).mpr ⟨((Commute.refl a).pow_right _).mul_right
            (Commute.symm (twist.mpr h)), (Commute.pow_right (twist.mpr h) _).mul_right
              (Commute.refl b)⟩
      rw [top, card_top, hG]
    · apply countPowers ha (t-1) 1 (fun x => x ∈ center G)
      intro x
      have fixed (i : ℕ) : a^i ∈ center G ↔ (a^(t-1))^i = 1 := by
        rw [comm, and_iff_right ((Commute.refl a).pow_right i).eq, mov,
          mul_left_inj, ← pow_mul a (t-1), Nat.mul_comm (t-1), pow_mul]
        conv_lhs => lhs; arg 2; rw [← Nat.sub_add_cancel tp]
        rw [pow_succ,mul_eq_right]
      simp only [mul_one]
      constructor
      · intro hx
        obtain ⟨i,rfl|rfl⟩ := forms x
        · exact ⟨i,rfl,(fixed _).mp hx⟩
        · have he := ((comm _).mp hx).1
          rw [← mul_assoc, ((Commute.refl a).pow_right i.val).eq, mul_assoc, mul_assoc] at he
          exact (h (twist.mp (mul_left_cancel he.symm))).elim
      · rintro ⟨i,rfl,hi⟩
        exact (fixed _).mpr hi
  · apply countPowers ha (t+1) b (fun x => orderOf x = 2)
    intro x
    have odd (i : ℕ) : Odd (orderOf (a^i)) :=
      Odd.of_dvd_nat ho ((orderOf_pow_dvd (x := a) i).trans ha.dvd)
    have test (i : ℕ) : orderOf (a^i*b) = 2 ↔ (a^(t+1))^i = 1 := by
      have ne : a^i*b ≠ 1 := by
        intro eq
        have hbi : b ∈ zpowers a := (eq_inv_of_mul_eq_one_right eq).symm ▸
          inv_mem (pow_mem (mem_zpowers a) i)
        have he := disjoint_def.mp hd hbi (mem_zpowers b)
        rw [he,orderOf_one] at hb
        omega
      rw [orderOf_eq_prime_iff, and_iff_left ne, sq, mul_assoc, ← mul_assoc b, mov,
        mul_assoc ((a^i)^t), ← sq b, ← hb, pow_orderOf_eq_one, mul_one,
        ← pow_succ', ← pow_mul, Nat.mul_comm i, pow_mul]
    constructor
    · intro hx
      obtain ⟨i,rfl|rfl⟩ := forms x
      · exact (Nat.not_even_iff_odd.mpr (odd _) (hx.symm ▸ even_two)).elim
      · exact ⟨i,rfl,(test _).mp hx⟩
    · rintro ⟨i,rfl,hi⟩
      exact (test _).mpr hi

end Arche.Lessons.Astra.ClassificationOrder2.Invariants
