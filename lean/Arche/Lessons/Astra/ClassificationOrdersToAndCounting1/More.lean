import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Faithful
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Rows
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Order27
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Fixed18
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Compare
import Arche.Lessons.Astra.ClassificationOrder2.OddHalf

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.More
open Shared Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1
open Arche.Drills.Items.TwentyAndTwentyEight

private def I {n : ℕ} (A B : Model n) := Nonempty (A.carrier ≃* B.carrier)
private lemma rev {n : ℕ} {A B : Model n} (h : I A B) : I B A :=
  h.map fun e => e.symm

private theorem count4 {n : ℕ} (A B C D : Model n)
    (cover : ∀ M : Model n, I M A ∨ I M B ∨ I M C ∨ I M D)
    (hAB : ¬ I A B)
    (hAC : ¬ I A C)
    (hAD : ¬ I A D)
    (hBC : ¬ I B C)
    (hBD : ¬ I B D)
    (hCD : ¬ I C D) :
    gnu n = 4 := by
  let L : Fin 4 → Model n := ![A,B,C,D]
  rw [← Nat.card_fin 4]
  apply Rows.transfer L
  · intro M
    rcases cover M with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (hAB e).elim
    · exact (hAC e).elim
    · exact (hAD e).elim
    · exact (hAB (rev e)).elim
    · exact (hBC e).elim
    · exact (hBD e).elim
    · exact (hAC (rev e)).elim
    · exact (hBC (rev e)).elim
    · exact (hCD e).elim
    · exact (hAD (rev e)).elim
    · exact (hBD (rev e)).elim
    · exact (hCD (rev e)).elim

private theorem count5 {n : ℕ} (A B C D E : Model n)
    (cover : ∀ M : Model n, I M A ∨ I M B ∨ I M C ∨ I M D ∨ I M E)
    (hAB : ¬ I A B)
    (hAC : ¬ I A C)
    (hAD : ¬ I A D)
    (hAE : ¬ I A E)
    (hBC : ¬ I B C)
    (hBD : ¬ I B D)
    (hBE : ¬ I B E)
    (hCD : ¬ I C D)
    (hCE : ¬ I C E)
    (hDE : ¬ I D E) :
    gnu n = 5 := by
  let L : Fin 5 → Model n := ![A,B,C,D,E]
  rw [← Nat.card_fin 5]
  apply Rows.transfer L
  · intro M
    rcases cover M with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (hAB e).elim
    · exact (hAC e).elim
    · exact (hAD e).elim
    · exact (hAE e).elim
    · exact (hAB (rev e)).elim
    · exact (hBC e).elim
    · exact (hBD e).elim
    · exact (hBE e).elim
    · exact (hAC (rev e)).elim
    · exact (hBC (rev e)).elim
    · exact (hCD e).elim
    · exact (hCE e).elim
    · exact (hAD (rev e)).elim
    · exact (hBD (rev e)).elim
    · exact (hCD (rev e)).elim
    · exact (hDE e).elim
    · exact (hAE (rev e)).elim
    · exact (hBE (rev e)).elim
    · exact (hCE (rev e)).elim
    · exact (hDE (rev e)).elim


private def box {n : ℕ} (G : Type) [Group G] (sz : Nat.card G = n) (hn : n ≠ 0 := by decide) :
    Model n := ⟨G,inferInstance,Nat.finite_of_card_ne_zero (sz.trans_ne hn),sz⟩

theorem eighteen : gnu 18 = 5 := by
  let L : Models.Label → Model 18 := fun i => box _ (Models.card i)
  rw [Rows.transfer L]
  · rw [Nat.card_eq_fintype_card]; decide
  · intro M
    exact (Fixed18.certificate M.size).2.1.exists
  · rintro i j ⟨e⟩
    exact Models.different i j e

theorem twentyEight : gnu 28 = 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,_⟩ := Compare.certificate (p := 7) (by decide)
  exact count4 (box _ a.size) (box _ b.size) (box _ c.size) (box _ d.size)
    (fun M => list28 M.size) ab ac ad bc bd cd

theorem twentySeven : gnu 27 = 5 := by
  have h := (Order27.centre (G := Shared.C 27) (Nat.card_zmod 27)).1
  obtain ⟨a,b,c,d,e⟩ := h.sizes
  exact count5 (box _ a) (box _ b) (box _ c) (box _ d) (box _ e)
    (fun M => (Order27.centre M.size).1.complete) h.separate₁ h.separate₂
    (h.cross (Shared.C 27)).1 (h.cross (Shared.C 27)).2 h.separate₃ (h.cross (Shared.C 9 × Shared.C 3)).1 (h.cross (Shared.C 9 × Shared.C 3)).2
    (h.cross (Fin 3 → Shared.C 3)).1 (h.cross (Fin 3 → Shared.C 3)).2 h.separate₄

open Arche.Lessons.Astra.ClassificationOrder2 in
theorem thirty : gnu 30 = 4 := by
  obtain ⟨a,b,c,d⟩ := Table.rows
  have distinct {G H : Type} [Group G] [Group H] {t u : ℕ}
      (h : ClassificationOrder2.Shared.Twist G 15 t)
      (k : ClassificationOrder2.Shared.Twist H 15 u) (ne : t ≠ u) :
      ¬ Nonempty (G ≃* H) := by
    rintro ⟨e⟩
    apply ne
    exact (OddHalf.classifyBySign k.1).2.2.1.unique
      (Table.row_iff.mpr (Table.carry e h)) (Table.row_iff.mpr k)
  refine count4 (box _ a.1) (box _ b.1) (box _ c.1) (box _ d.1) ?_
    (distinct a b (by decide)) (distinct a c (by decide)) (distinct a d (by decide))
    (distinct b c (by decide)) (distinct b d (by decide)) (distinct c d (by decide))
  intro M
  obtain ⟨_,h,_⟩ := (OddHalf.classifyBySign M.size).2.2.1
  rcases h with h|h|h|h
  · exact .inl h.2
  · exact .inr (.inl h.2)
  · exact .inr (.inr (.inl h.2))
  · exact .inr (.inr (.inr h.2))

open Subgroup

private theorem outside {G : Type} [Group G] (H K : Subgroup G)
    (ne : ¬ Nat.card H ∣ Nat.card K) : ∃ x ∈ H, x ∉ K := by
  by_contra! h
  exact ne (card_dvd_of_le (show H ≤ K from fun x hx => h x hx))

/-- With no element of order four the subgroup of size four has exponent two.
Its action on the normal five-group has a nontrivial kernel. -/
private theorem noFour {G : Type} [Group G] [Finite G] (size : Nat.card G = 20)
    (a : G) (ha : orderOf a = 5) (act : ∀ g : G, ∃ t : ℕ, g*a*g⁻¹ = a^t)
    (no : ¬ ∃ g : G, orderOf g = 4) :
    Nonempty (G ≃* C 10 × C 2) ∨ Nonempty (G ≃* DihedralGroup 10) := by
  obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2)
    (by rw [size]; decide)
  have sqH (x : G) (hx : x ∈ H) : x^2 = 1 := by
    have d : orderOf x ∣ 4 := by
      rw [← Subgroup.orderOf_mk x hx]
      exact (_root_.orderOf_dvd_natCard _).trans hH.dvd
    have n : orderOf x ≠ 4 := fun e => no ⟨x,e⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    have := Nat.le_of_dvd (by decide) d
    have small : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
    exact small ⟨orderOf x,by omega⟩ d n
  have signs (x : G) (hx : x ∈ H) : x*a*x⁻¹ = a ∨ x*a*x⁻¹ = a⁻¹ := by
    obtain ⟨t,ht⟩ := act x
    have e : (t : ZMod 5)^2 = 1 := twist_pow ha ht (by rw [sqH x hx,one_mul,mul_one])
    rw [ht]
    rcases sq_eq_one_iff.mp e with pos|neg
    · left
      have d : t ≡ 1 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using pos)
      exact (pow_eq_pow_iff_modEq.mpr (ha ▸ d)).trans (pow_one a)
    · right
      have d : t+1 ≡ 0 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [neg])
      rw [eq_inv_iff_mul_eq_one,← pow_succ]
      exact (pow_eq_pow_iff_modEq.mpr (ha ▸ d)).trans (pow_zero a)
  have ker : ∃ z ∈ H, z ≠ 1 ∧ z*a*z⁻¹ = a := by
    obtain ⟨x,hx,nx⟩ := outside H ⊥ (by rw [hH,card_bot]; decide)
    have xne : x ≠ 1 := fun h => nx (mem_bot.mpr h)
    have ox := orderOf_eq_prime (sqH _ hx) xne
    obtain ⟨y,hy,ny⟩ := outside H (zpowers x) (by rw [hH,Nat.card_zpowers,ox]; decide)
    rcases signs _ hx with e|e
    · exact ⟨x,hx,xne,e⟩
    rcases signs _ hy with f|f
    · exact ⟨y,hy,fun e => ny (e ▸ (zpowers x).one_mem),f⟩
    refine ⟨x*y,H.mul_mem hx hy,fun h => ny ?_,?_⟩
    · rw [eq_inv_of_mul_eq_one_right h]
      exact inv_mem (mem_zpowers _)
    · rw [show x*y*a*(x*y)⁻¹ = x*(y*a*y⁻¹)*x⁻¹ by group, f, ← conj_inv, e, inv_inv]
  obtain ⟨z,hz,nz,zc⟩ := ker
  have oz := orderOf_eq_prime (sqH _ hz) nz
  have az : Commute a z := (mul_inv_eq_iff_eq_mul.mp zc).symm
  have ord : orderOf (a*z) = 10 := by
    rw [az.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha,oz]; decide),ha,oz]
  obtain ⟨s,hs,out⟩ := outside H (zpowers (a*z)) (by rw [hH,Nat.card_zpowers,ord]; decide)
  have os := orderOf_eq_prime (sqH _ hs) (fun e => out (e ▸ (zpowers _).one_mem))
  have hi := powers_inj ord
  have hd := disj_of_two hi (sqH _ hs) fun x h =>
    out (h ▸ (zpowers (a*z)).pow_mem (mem_zpowers _) x.toAdd.val)
  have sur := surj_of_card hi os hd (by simp [size])
  have comm : s*z*s⁻¹ = z := by
    have q := sqH _ (H.mul_mem hs hz)
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rw [← sq,sqH _ hs])
    have zi : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← sq,sqH _ hz])
    rw [sq,mul_eq_one_iff_eq_inv,mul_inv_rev,si,zi] at q
    rw [q,mul_inv_cancel_right]
  rcases signs _ hs with h|h
  · left
    refine Split.iso ⟨fun x => ?_,hi,os,hd,sur⟩ (split_prod 10)
    rw [powers_apply,← conj_pow,← conj_mul,h,comm]
  · right
    refine Split.iso ⟨fun x => ?_,hi,os,hd,sur⟩ (split_dihedral 10)
    rw [map_inv,powers_apply,← conj_pow,← conj_mul,h,comm,← inv_pow,mul_inv_rev,
      inv_eq_of_mul_eq_one_left (show z*z = 1 by rw [← sq,sqH _ hz]),az.inv_left.eq]

theorem twenty : gnu 20 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,ex,rows⟩ := Compare.certificate (p := 5) (by decide)
  obtain ⟨i,hi⟩ := ex (by decide)
  obtain ⟨e,ae,be,ce,de⟩ := rows i hi
  refine count5 (box _ a.size) (box _ b.size) (box _ c.size) (box _ d.size)
    (box _ e.size) ?_ ab ac ad ae bc bd be cd ce de
  intro M
  obtain ⟨x,hx,act⟩ := exists_normal_generator (p := 5) (by decide) (by decide) M.size
  by_cases four : ∃ y : M.carrier, orderOf y = 4
  · obtain ⟨y,hy⟩ := four
    obtain ⟨t,ht⟩ := act y
    have step : Faithful.Pair 5 x y t := ⟨M.size,hx,hy,by rw [zpow_natCast,ht]⟩
    obtain ⟨one,minus,full⟩ := Faithful.exhibit (by decide) step
    have eq : ((t : ℤ) : ZMod 5)^4 = 1 := by
      rw [Int.cast_natCast]
      exact twist_pow hx ht (by rw [← hy,pow_orderOf_eq_one,one_mul,mul_one])
    have div := orderOf_dvd_of_pow_eq_one eq
    by_cases four' : orderOf ((t : ℤ) : ZMod 5) = 4
    · exact .inr (.inr (.inr (.inr (full (by decide) four' i hi))))
    have f : ∀ n : Fin 5, n.val ∣ 4 → n.val ≠ 4 → n.val ∣ 2 := by decide
    have sq := orderOf_dvd_iff_pow_eq_one.mp (f ⟨_,Nat.lt_succ_of_le
      (Nat.le_of_dvd (by decide) div)⟩ div four')
    rcases sq_eq_one_iff.mp sq with pos|neg
    · exact .inl (one pos)
    · exact .inr (.inr (.inr (.inl (minus neg))))
  · rcases noFour M.size x hx act four with p|q
    · exact .inr (.inl p)
    · exact .inr (.inr (.inl q))

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.More
