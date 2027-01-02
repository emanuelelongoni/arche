import Mathlib

namespace Arche.Lessons.Astra.PgroupsElementaryAbelian1.Product
variable {A : Type*} [CommGroup A] {p d : ℕ} [hp : Fact p.Prime]

/-- The exponents in a complete period that yield p-th roots of one
are exactly the p multiples of p^(a-1). -/
lemma cyclic [IsCyclic A] (a : ℕ) (ha : 1 ≤ a) (h : Nat.card A = p ^ a) :
    Nat.card (powMonoidHom (α := A) p).ker = p := by
  have pp := hp.out.pos
  let q := p ^ (a-1)
  have qp : 0 < q := pow_pos pp _
  have : Finite A := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero a pp.ne')
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := A)
  have ord : orderOf g = q * p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, h]
    exact (pow_succ p (a-1)).symm.trans (by rw [Nat.sub_add_cancel ha]) |>.symm
  have iff (j : ℕ) : g ^ j ∈ (powMonoidHom p).ker ↔ q ∣ j := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ord]
    exact ⟨Nat.dvd_of_mul_dvd_mul_right pp, fun e => Nat.mul_dvd_mul_right e p⟩
  let f : Fin p → (powMonoidHom (α := A) p).ker :=
    fun i => ⟨g ^ (q * i.val), (iff _).mpr (dvd_mul_right _ _)⟩
  have lt (i : Fin p) : q * i.val < orderOf g := ord.symm ▸ Nat.mul_lt_mul_of_pos_left i.isLt qp
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have eq : g ^ (q * i.val) = g ^ (q * j.val) := congrArg Subtype.val e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left qp (pow_injOn_Iio_orderOf (lt i) (lt j) eq))
    · rintro ⟨x,hx⟩
      let k := (finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨x,hg x⟩
      have ek : g ^ k.val = x :=
        pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) ⟨x,hg x⟩
      obtain ⟨j,hj⟩ := (iff k.val).mp (ek.symm ▸ hx)
      have hjp : j < p := by
        have hlt := k.isLt
        rw [hj,ord] at hlt
        exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
      exact ⟨⟨j,hjp⟩, Subtype.ext (show g ^ (q * j) = x by rw [← hj,ek])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

theorem general (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) (C : Fin d → Type*)
    [∀ i, CommGroup (C i)] [∀ i, IsCyclic (C i)]
    (hc : ∀ i, Nat.card (C i) = p ^ a i) (e : A ≃* (∀ i, C i)) :
    Nat.card (powMonoidHom (α := A) p).ker = p ^ d := by
  let f : (powMonoidHom (α := A) p).ker ≃ (∀ i, (powMonoidHom (α := C i) p).ker) :=
    { toFun x i := ⟨e x.val i, by
        have h : x.val ^ p = 1 := x.property
        have he : (e x.val) ^ p = 1 := by rw [← map_pow, h, map_one]
        exact congrFun he i⟩
      invFun y := ⟨e.symm (fun i => (y i).val), by
        have h : (fun i => (y i).val) ^ p = 1 := funext fun i => (y i).property
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, h, map_one]⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.val)
      right_inv y := funext fun i => Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  rw [Nat.card_congr f, Nat.card_pi, Finset.prod_congr rfl (fun i _ => cyclic (a i) (ha i) (hc i))]
  simp

theorem count (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i)
    (e : A ≃* (∀ i, Multiplicative (ZMod (p ^ a i)))) :
    Nat.card (powMonoidHom (α := A) p).ker = p ^ d := by
  refine general a ha _ ?_ e
  intro i
  have : NeZero (p ^ a i) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end Arche.Lessons.Astra.PgroupsElementaryAbelian1.Product
