import Arche.Lessons.Astra.ClaimsSmallGroups1.Clock

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Thirty

open Clock

variable {m : ℕ} {G : Type*} [Group G]

/-- The semidirect action has order dividing both n and φ(n). -/
theorem calm [Finite G] (sf : Squarefree (Nat.card G))
    (cp : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  obtain ⟨N, H, φ, e, hH, hN, cop⟩ :=
    isZGroup_iff_exists_mulEquiv.mp (IsZGroup.of_squarefree sf)
  have he : φ = 1 := by
    apply MonoidHom.range_eq_bot_iff.mp
    apply Subgroup.card_eq_one.mp
    apply Nat.eq_one_of_dvd_coprimes cp
    · exact (Subgroup.card_range_dvd φ).trans H.card_subgroup_dvd_card
    · have h := φ.range.card_subgroup_dvd_card
      rw [hN.card_mulAut] at h
      exact h.trans (Nat.totient_dvd_of_dvd N.card_subgroup_dvd_card)
  subst φ
  have : IsCyclic (N × H) := Group.isCyclic_prod_iff.mpr ⟨hN, hH, cop⟩
  let f := (e.trans SemidirectProduct.mulEquivProd).symm
  exact isCyclic_of_surjective f f.surjective

abbrev Choice (m : ℕ) := {u : ZMod m // u ^ 2 = 1}

def rule (t : Choice m) : Rule m := ⟨t.val, 0, by rw [← pow_two]; exact t.property, mul_zero _⟩

abbrev Model (t : Choice m) := Pair (rule t)

def Realizes (a b : G) (t : Choice m) : Prop :=
  orderOf a = m ∧ orderOf b = 2 ∧ b * a * b⁻¹ = a ^ t.val.val

variable [NeZero m]

theorem model_realizes (t : Choice m) : Realizes (Pair.a (rule t)) (Pair.b (rule t)) t := by
  refine ⟨Pair.a_order _, orderOf_eq_prime ?_ ?_, Pair.conjugate _⟩
  · rw [Pair.square]
    rw [show (rule t).c = 0 by rfl, ZMod.val_zero, pow_zero]
  · intro h
    apply Pair.outside (rule t)
    rw [h]
    exact Subgroup.one_mem _

theorem realizes [Finite G] (size : Nat.card G = 2 * m)
    (odd : Odd m) (sf : Squarefree m) (cp : m.Coprime m.totient) :
    ∃ (t : Choice m) (a b : G), Realizes a b t := by
  obtain ⟨H, hN, _, hH⟩ := half_of_a_group size odd
  have : IsCyclic H := calm (by rwa [hH]) (by rwa [hH])
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := H)
  let a := (u : G)
  have ha : orderOf a = m := (Subgroup.orderOf_coe u).trans
    ((orderOf_eq_card_of_forall_mem_zpowers hu).trans hH)
  have he : Subgroup.zpowers a = H :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.property)
      (by rw [Nat.card_zpowers, ha, hH])
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [size]; exact dvd_mul_right _ _)
  have conj : b * a * b⁻¹ ∈ Subgroup.zpowers a := by
    rw [he]
    exact hN.conj_mem a u.property b
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at conj
  obtain ⟨n, hn⟩ := conj
  have hc : b * a * b⁻¹ = a ^ (n : ZMod m).val := by
    rw [← hn, pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hs : b ^ 2 = a ^ (0 : ZMod m).val := by
    rw [ZMod.val_zero, pow_zero, ← hb, pow_orderOf_eq_one]
  exact ⟨⟨n, (necessary a b n 0 ha hc hs).1⟩, a, b, ha, hb, hc⟩

variable {a b x y : G} {t s : Choice m}

theorem Realizes.index (h : Realizes a b t) (size : Nat.card G = 2 * m) :
    (Subgroup.zpowers a).index = 2 := by
  have he := (Subgroup.zpowers a).index_mul_card
  rw [Nat.card_zpowers, h.1, size] at he
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos m) he

omit [NeZero m] in
theorem outside (odd : Odd m) (ha : orderOf a = m) (hb : orderOf b = 2) :
    b ∉ Subgroup.zpowers a := by
  intro h
  have hd := orderOf_dvd_of_mem_zpowers h
  rw [ha, hb] at hd
  obtain ⟨k, hk⟩ := odd
  omega

/-- On the cyclic half, all elements of the other half act by the same power. -/
theorem Realizes.unique [Finite G] (h : Realizes a b t) (k : Realizes x y s)
    (size : Nat.card G = 2 * m) (odd : Odd m) : t = s := by
  have hi := h.index size
  have hx : x ∈ Subgroup.zpowers a := by
    obtain ⟨n, hn⟩ := odd
    have e : x = (x ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, show (n + 1) * 2 = m + 1 by omega, pow_succ,
        ← k.1, pow_orderOf_eq_one, one_mul]
    rw [e]
    exact Subgroup.sq_mem_of_index_two hi _
  have hy : y * b⁻¹ ∈ Subgroup.zpowers a := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, Subgroup.inv_mem_iff]
    exact iff_of_false (outside odd h.1 k.2.1) (outside odd h.1 h.2.1)
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hx hy
  obtain ⟨n, hn⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hc : x ^ t.val.val = x ^ s.val.val := by
    rw [← k.2.2, ← hn, show y = a ^ l * b by rw [hl, inv_mul_cancel_right]]
    rw [mul_inv_rev, mul_assoc (a ^ l) b, mul_assoc, ← mul_assoc _ b⁻¹,
        ← conj_pow, h.2.2, ← pow_mul, ← pow_mul, Nat.mul_comm n,
        ← mul_assoc, (Commute.pow_pow (Commute.refl a) l (t.val.val * n)).eq, mul_inv_cancel_right]
  rw [pow_eq_pow_iff_modEq, k.1, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
  exact Subtype.ext hc

private def clockPow (a : G) (z : ZMod m) := a ^ z.val

private theorem castPow (ha : orderOf a = m) (n : ℕ) :
    clockPow a (n : ZMod m) = a ^ n := by
  rw [clockPow, pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

private theorem addPow (ha : orderOf a = m) (z w : ZMod m) :
    clockPow a (z + w) = clockPow a z * clockPow a w := by
  rw [clockPow, clockPow, clockPow, ← pow_add, pow_eq_pow_iff_modEq, ha,
    ← ZMod.natCast_eq_natCast_iff]
  simp

private theorem move (h : Realizes a b t) (w : ZMod m) :
    b * clockPow a w = clockPow a (t.val * w) * b := by
  rw [← mul_inv_eq_iff_eq_mul, clockPow, ← conj_pow, h.2.2, ← pow_mul, clockPow,
    pow_eq_pow_iff_modEq, h.1, ← ZMod.natCast_eq_natCast_iff]
  simp

def interpret (a b : G) (p : Model t) : G :=
  if p.i then clockPow a p.k * b else clockPow a p.k

theorem interpret_mul (h : Realizes a b t) (p q : Model t) :
    interpret a b (p * q) = interpret a b p * interpret a b q := by
  have hs : b * b = 1 := by rw [← pow_two, ← h.2.1, pow_orderOf_eq_one]
  rcases p with ⟨z, i⟩
  rcases q with ⟨w, j⟩
  have h₀ : (rule t).c = 0 := rfl
  have h₁ : (rule t).t = t.val := rfl
  cases i <;> cases j <;> simp [interpret, Pair.prod, h₀, h₁, addPow h.1, mul_assoc]
  · rw [move h]
  · rw [← mul_assoc b, move h, mul_assoc, hs, mul_one]

theorem model_iso [Finite G] (h : Realizes a b t)
    (size : Nat.card G = 2 * m) (odd : Odd m) : Nonempty (Model t ≃* G) := by
  have : Finite (Model t) :=
    Nat.finite_of_card_ne_zero (by rw [Pair.card]; exact mul_ne_zero (by decide) (NeZero.ne m))
  let f : Model t → G := interpret a b
  have sur : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ Subgroup.zpowers a
    · rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨⟨n, false⟩, (castPow h.1 n).trans hn⟩
    · have he : x * b⁻¹ ∈ Subgroup.zpowers a := by
        rw [Subgroup.mul_mem_iff_of_index_two (h.index size), Subgroup.inv_mem_iff]
        exact iff_of_false hx (outside odd h.1 h.2.1)
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at he
      obtain ⟨n, hn⟩ := he
      refine ⟨⟨n, true⟩, ?_⟩
      change clockPow a (n : ZMod m) * b = x
      rw [castPow h.1, hn, inv_mul_cancel_right]
  exact ⟨{ Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
          ⟨sur, (Pair.card _).trans size.symm⟩) with map_mul' := interpret_mul h }⟩

/-- Exactly k kinds means a family of k groups of the required size,
pairwise nonisomorphic and representing every group of this size. -/
def Kinds (n k : ℕ) : Prop :=
  ∃ (M : Fin k → Type) (_ : ∀ i, Group (M i)),
    (∀ i, Nat.card (M i) = n) ∧
    (∀ i j, (M i ≃* M j) → i = j) ∧
    ∀ (L : Type) [Group L], Nat.card L = n → ∃ i, Nonempty (M i ≃* L)

theorem kinds (odd : Odd m) (sf : Squarefree m) (cp : m.Coprime m.totient)
    {k : ℕ} (count : Nat.card (Choice m) = k) : Kinds (2 * m) k := by
  let e := (Finite.equivFinOfCardEq count).symm
  refine ⟨fun i => Model (e i), fun _ => inferInstance, fun _ => Pair.card _, ?_, ?_⟩
  · intro i j f
    have : Finite (Model (e j)) :=
      Nat.finite_of_card_ne_zero (by rw [Pair.card]; exact mul_ne_zero (by decide) (NeZero.ne m))
    have hi := model_realizes (e i)
    have h : Realizes (f (Pair.a (rule (e i)))) (f (Pair.b (rule (e i)))) (e i) := by
      refine ⟨(f.orderOf_eq _).trans hi.1, (f.orderOf_eq _).trans hi.2.1, ?_⟩
      rw [← map_mul, ← map_inv, ← map_mul, hi.2.2, map_pow]
    exact e.injective (h.unique (model_realizes (e j)) (Pair.card _) odd)
  · intro L g size
    have : Finite L := Nat.finite_of_card_ne_zero (by rw [size]; exact mul_ne_zero (by decide) (NeZero.ne m))
    obtain ⟨t, a, b, h⟩ := realizes size odd sf cp
    obtain ⟨i, rfl⟩ := e.surjective t
    exact ⟨i, model_iso h size odd⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem thirty : Kinds 30 4 ∧ Kinds 510 8 := by
  have sf : Squarefree 15 := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
  constructor
  · apply kinds (m := 15) (by decide) sf (by decide)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · have sf' : Squarefree 255 := (Nat.squarefree_mul (by decide : Nat.Coprime 15 17)).mpr
      ⟨sf, (by decide : Nat.Prime 17).squarefree⟩
    apply kinds (m := 255) (by decide) sf' (by decide)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide

end Arche.Lessons.Astra.ClaimsSmallGroups1.Thirty
