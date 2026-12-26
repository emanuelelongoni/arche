import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal
import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Repeat

namespace Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Change
open Subgroup
variable {G H : Type*} [Group G] [Group H] {a b : G} {x y : H}
  {t u : ℤ} {m n p q k : ℕ}

theorem replacePower (hm : 0 < m) (hn : 0 < n) (hg : Nat.card G = m*n)
    (ha : orderOf a = m) (hb : orderOf b = n)
    (hd : Disjoint (zpowers a) (zpowers b)) (ht : b*a*b⁻¹ = a^t)
    (_hk : 0 < k) (hc : k.Coprime n) :
    orderOf (b^k) = n ∧ zpowers (b^k) = zpowers b ∧
    b^k*a*(b^k)⁻¹ = a^(t^k) ∧ Disjoint (zpowers a) (zpowers (b^k)) ∧
    ∀ (K : Type*) [Group K] (x y : K) (u : ℤ), Nat.card K = m*n →
      orderOf x = m → orderOf y = n → Disjoint (zpowers x) (zpowers y) →
      y*x*y⁻¹ = x^u → u ≡ t^k [ZMOD (m : ℤ)] → Nonempty (G ≃* K) := by
  have fin : Finite G := Nat.finite_of_card_ne_zero (hg ▸ (Nat.mul_pos hm hn).ne')
  have ord : orderOf (b^k) = n := by
    rw [(isOfFinOrder_of_finite b).orderOf_pow,hb,hc.symm.gcd_eq_one,Nat.div_one]
  have eq : zpowers (b^k) = zpowers b := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers b) k))
    rw [Nat.card_zpowers,Nat.card_zpowers,hb,ord]
  have tw : b^k*a*(b^k)⁻¹ = a^(t^k) := by simpa using Repeat.iterated ht k 1
  have dis : Disjoint (zpowers a) (zpowers (b^k)) := eq.symm ▸ hd
  refine ⟨ord,eq,tw,dis,?_⟩
  intro K _ x y u hK hx hy d hu e
  obtain ⟨iso,_⟩ := Normal.iso hm hn hg ha ord dis tw hK hx hy d hu e
  exact ⟨iso⟩

private lemma unitRoot (hp : p.Prime) (hq : q.Prime)
    (e : t^p ≡ 1 [ZMOD (q : ℤ)]) (ne : ¬ t ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ z : (ZMod q)ˣ, z.val = t ∧ z ∈ Repeat.roots p q ∧ z ≠ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have pow : (t : ZMod q)^p = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr e
  have nz : (t : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at pow
    exact zero_ne_one pow
  refine ⟨Units.mk0 _ nz,rfl,?_,?_⟩
  · change (Units.mk0 _ nz)^p = 1
    exact Units.ext (by simpa using pow)
  · intro h
    apply ne
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
    exact congrArg Units.val h

theorem twoPrimes (hp : p.Prime) (hq : q.Prime) (lt : p < q) (dv : p ∣ q-1)
    (hg : Nat.card G = p*q) (hh : Nat.card H = p*q)
    (ha : orderOf a = q) (hb : orderOf b = p) (hx : orderOf x = q) (hy : orderOf y = p)
    (ht : b*a*b⁻¹ = a^t) (hu : y*x*y⁻¹ = x^u)
    (nt : ¬ t ≡ 1 [ZMOD (q : ℤ)]) (nu : ¬ u ≡ 1 [ZMOD (q : ℤ)]) :
    Nonempty (G ≃* H) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have cop := (Nat.coprime_primes hq hp).mpr lt.ne'
  have dg : Disjoint (zpowers a) (zpowers b) := disjoint_of_coprime_natCard (by
    rwa [Nat.card_zpowers,Nat.card_zpowers,ha,hb])
  have dh : Disjoint (zpowers x) (zpowers y) := disjoint_of_coprime_natCard (by
    rwa [Nat.card_zpowers,Nat.card_zpowers,hx,hy])
  obtain ⟨z,hz,mz,nz⟩ := unitRoot hp hq
    (Repeat.congruence ha ht hp.pos (hb ▸ pow_orderOf_eq_one b)).1 nt
  obtain ⟨w,hw,mw,nw⟩ := unitRoot hp hq
    (Repeat.congruence hx hu hp.pos (hy ▸ pow_orderOf_eq_one y)).1 nu
  obtain ⟨card,_,gen⟩ := (Repeat.rootCount p q hp hq).2 dv
  have ez := gen z mz nz
  have ord : orderOf z = p := by rw [← Nat.card_zpowers,ez,card]
  rw [← ez,mem_zpowers_iff_mem_range_orderOf,ord] at mw
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp mw
  have kn : k ≠ 0 := by rintro rfl; exact nw (by simpa using e.symm)
  have ck := (Nat.coprime_of_lt_prime kn (Finset.mem_range.mp hk) hp).symm
  rw [Nat.mul_comm p q] at hg hh
  apply (replacePower hq.pos hp.pos hg ha hb dg ht (Nat.pos_of_ne_zero kn) ck).2.2.2.2 H x y u hh hx hy dh hu
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow,← hz,← hw,← Units.val_pow_eq_pow_val,e]

theorem certificate : (type_of% (@replacePower)) ∧ (type_of% (@twoPrimes)) :=
  ⟨@replacePower,@twoPrimes⟩

end Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Change
