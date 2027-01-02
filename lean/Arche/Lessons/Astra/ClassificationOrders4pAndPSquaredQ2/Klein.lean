import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral

noncomputable section
namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Klein
open Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral
open Function
open scoped Classical IsKleinFour

variable {p : ℕ} [hp' : Fact p.Prime] {K : Type*} [Group K] [IsKleinFour K]

lemma invol (x : K) (h : x ≠ 1) : orderOf x = 2 := by
  have : Nontrivial K := ⟨x,1,h⟩
  exact (Monoid.exponent_eq_prime_iff Nat.prime_two).mp IsKleinFour.exponent_two x h

lemma sign (f : K →* (ZMod p)ˣ) (x : K) : f x = 1 ∨ f x = -1 := by
  have h : (f x).val ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,pow_two,IsKleinFour.mul_self,map_one,Units.val_one]
  exact (sq_eq_one_iff.mp h).imp Units.ext Units.ext

lemma other (s : K) : ∃ x : K, x ≠ 1 ∧ x ≠ s := by
  let := Fintype.ofFinite K
  by_contra! h
  have sub : Finset.univ ⊆ ({1,s} : Finset K) := by
    intro x _
    by_cases e : x = 1
    · simp [e]
    simp [h x e]
  have he := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_univ,IsKleinFour.card_four',Finset.card_singleton] at he
  omega

lemma kernel (f : K →* (ZMod p)ˣ) {s : K} (hs : f s ≠ 1) :
    ∃ k : K, k ≠ 1 ∧ f k = 1 ∧ ∀ y, f y = 1 ↔ y = 1 ∨ y = k := by
  have sne : s ≠ 1 := fun h => hs (h.symm ▸ map_one f)
  obtain ⟨x,hx,hxs⟩ := other s
  have ex : ∃ k : K, k ≠ 1 ∧ f k = 1 := by
    by_cases h : f x = 1
    · exact ⟨x,hx,h⟩
    refine ⟨x*s,?_,?_⟩
    · rw [Ne,mul_eq_one_iff_eq_inv,IsKleinFour.inv_eq_self]
      exact hxs
    rw [map_mul,(sign f x).resolve_left h,(sign f s).resolve_left hs,neg_mul_neg,one_mul]
  obtain ⟨k,hk,hfk⟩ := ex
  have sk : s ≠ k := fun e => hs (e.symm ▸ hfk)
  refine ⟨k,hk,hfk,fun y => ⟨fun h => ?_,?_⟩⟩
  · by_contra! bad
    have sy : s ≠ y := fun e => hs (e.symm ▸ h)
    have e := IsKleinFour.eq_mul_of_ne_all hk bad.1 bad.2.symm sne sk sy
    exact hs (by rw [e,map_mul,hfk,h,one_mul])
  rintro (rfl | rfl)
  · exact map_one _
  exact hfk

lemma negVal (hp : 5 ≤ p) : (-1 : ZMod p).val = p-1 := by
  cases p with
  | zero => omega
  | succ n => exact ZMod.val_neg_one n

lemma negNe (hp : 5 ≤ p) : (-1 : (ZMod p)ˣ) ≠ 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  intro h
  have t : (-1 : ZMod p).val = (1 : ZMod p).val :=
    congrArg (fun z : (ZMod p)ˣ => z.val.val) h
  rw [negVal hp,ZMod.val_one] at t
  omega

theorem classify {G : Type*} [Group G] [Finite G] (hp : 5 ≤ p) (hc : Nat.card G = 4*p)
    (a : G) (ha : orderOf a = p) (Q : Subgroup G) (hq : Nat.card Q = 4) (χ : G →* (ZMod p)ˣ)
    (tw : ∀ g : G, g*a*g⁻¹ = a ^ (χ g).val.val) (ker : ∀ g : G, χ g = 1 ↔ Commute g a)
    (klein : ¬ ∃ q : Q, orderOf q = 4) (nontriv : ¬ ∀ q : Q, Commute q.val a) :
    Nonempty (G ≃* DihedralGroup (2*p)) := by
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsKleinFour Q := by
    refine ⟨hq,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
    intro x hx
    have d := orderOf_dvd_natCard x
    rw [hq] at d
    have one : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
    have four : orderOf x ≠ 4 := fun he => klein ⟨x,he⟩
    have le := Nat.le_of_dvd (by decide) d
    interval_cases orderOf x <;> omega
  let f := χ.comp Q.subtype
  obtain ⟨s,hs⟩ := not_forall.mp nontriv
  have fs : f s ≠ 1 := fun he => hs ((ker _).mp he)
  have sne : s ≠ 1 := fun h => fs (h.symm ▸ map_one f)
  obtain ⟨k,hk,hfk,-⟩ := kernel f fs
  have ck := (ker k.val).mp hfk
  have ok : orderOf k.val = 2 := (orderOf_injective Q.subtype Subtype.val_injective k).trans (invol k hk)
  have os : orderOf s.val = 2 := (orderOf_injective Q.subtype Subtype.val_injective s).trans (invol s sne)
  have rho : orderOf (a*k.val) = 2*p := by
    have co := (Nat.coprime_primes hp'.out Nat.prime_two).mpr (by omega)
    rw [ck.symm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha,ok]; exact co),ha,ok,mul_comm]
  have si : s.val*a*s.val⁻¹ = a⁻¹ := by
    have m : χ s.val = -1 := (sign f s).resolve_left fs
    rw [tw,m,show (-1 : (ZMod p)ˣ).val.val = p-1 from negVal hp]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),← ha,pow_orderOf_eq_one]
  have sk : Commute s.val k.val := congrArg Subtype.val
    (mul_comm_of_exponent_two IsKleinFour.exponent_two s k)
  have inv : s.val*(a*k.val)*s.val⁻¹ = (a*k.val)⁻¹ := by
    calc
      _ = (s.val*a*s.val⁻¹)*(s.val*k.val*s.val⁻¹) := by group
      _ = _ := by
        rw [si,sk.mul_inv_cancel,← ck.eq,mul_inv_rev,show k.val⁻¹=k.val from
          congrArg Subtype.val (IsKleinFour.inv_eq_self k)]
  obtain ⟨e,_⟩ := (recognise (by omega) (by omega) rho os inv).2
  exact ⟨e⟩

/-- The identity labels the trivial character. If `1 ≠ -1` modulo `p`, a nonidentity element labels
the character with that one nonidentity element in its kernel. -/
def character (p : ℕ) (k : K) : K →* (ZMod p)ˣ where
  toFun x := if k = 1 ∨ x = 1 ∨ x = k then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    by_cases hk : k = 1
    · simp [hk]
    by_cases hx : x = 1
    · simp [hx]
    by_cases hy : y = 1
    · simp [hy]
    by_cases hxy : x = y
    · subst y
      rw [IsKleinFour.mul_self]
      by_cases h : x = k <;> simp [h,hx,hk]
    have hne : x*y ≠ 1 := by rw [Ne,mul_eq_one_iff_eq_inv,IsKleinFour.inv_eq_self]; exact hxy
    by_cases h : x = k
    · subst k
      simp [hx,hy,Ne.symm hxy,hne]
    by_cases j : y = k
    · subst k
      simp [hx,hy,hxy,hne]
    have e := IsKleinFour.eq_mul_of_ne_all hx hy hxy hk (Ne.symm h) (Ne.symm j)
    simp [h,j,hk,hx,hy,e.symm]

lemma label (hp : 5 ≤ p) (k x : K) :
    character p k x = 1 ↔ k = 1 ∨ x = 1 ∨ x = k := by
  change (if k = 1 ∨ x = 1 ∨ x = k then (1 : (ZMod p)ˣ) else -1) = 1 ↔ _
  split <;> simp_all [negNe hp]

lemma allLabels (hp : 5 ≤ p) : Bijective (character p (K := K)) := by
  constructor
  · intro x y h
    have same (t : K) : (x = 1 ∨ t = 1 ∨ t = x) ↔ (y = 1 ∨ t = 1 ∨ t = y) := by
      rw [← label hp,← label hp,h]
    by_cases hx : x = 1
    · obtain ⟨t,ht,hty⟩ := other y
      exact hx.trans (((same t).mp (.inl hx)).resolve_right (not_or.mpr ⟨ht,hty⟩)).symm
    by_cases hy : y = 1
    · obtain ⟨t,ht,htx⟩ := other x
      exact (hx (((same t).mpr (.inl hy)).resolve_right (not_or.mpr ⟨ht,htx⟩))).elim
    exact (((same x).mp (.inr (.inr rfl))).resolve_left hy).resolve_left hx
  intro f
  by_cases h : ∀ t, f t = 1
  · refine ⟨1,MonoidHom.ext fun x => ?_⟩
    rw [h]; exact (label hp _ _).mpr (.inl rfl)
  obtain ⟨s,hs⟩ := not_forall.mp h
  obtain ⟨k,hk,_,he⟩ := kernel f hs
  refine ⟨k,MonoidHom.ext fun x => ?_⟩
  have test : character p k x = 1 ↔ f x = 1 := by rw [label hp,he,or_iff_right hk]
  by_cases hx : f x = 1
  · exact (test.mpr hx).trans hx.symm
  exact ((sign (character p k) x).resolve_left (mt test.mp hx)).trans ((sign f x).resolve_left hx).symm

theorem count (hp : 5 ≤ p) (K : Type*) [Group K] [IsKleinFour K] :
    Nat.card (K →* (ZMod p)ˣ) = 4 :=
  (Nat.card_congr (Equiv.ofBijective _ (allLabels (K := K) hp))).symm.trans IsKleinFour.card_four

theorem sameClass (hp : 5 ≤ p) (f g : K →* (ZMod p)ˣ) :
    (∃ e : MulAut K, ∀ x, g (e x) = f x) ↔ (f = 1 ↔ g = 1) := by
  constructor
  · rintro ⟨e,h⟩
    constructor
    · intro a
      ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [h,a]; rfl
    · intro a
      exact MonoidHom.ext fun x => by rw [← h,a]; rfl
  intro h
  by_cases hf : f = 1
  · exact ⟨1,fun x => by rw [h.mp hf,hf]; rfl⟩
  obtain ⟨k,rfl⟩ := (allLabels hp).2 f
  obtain ⟨l,rfl⟩ := (allLabels hp).2 g
  have triv : character p (1 : K) = 1 := MonoidHom.ext fun x => (label hp _ _).mpr (.inl rfl)
  have hk : k ≠ 1 := fun e => hf (e.symm ▸ triv)
  have hl : l ≠ 1 := fun e => hf (h.mpr (e.symm ▸ triv))
  let e := IsKleinFour.mulEquiv (Equiv.swap k l) (Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm)
  have ek : e k = l := Equiv.swap_apply_left k l
  refine ⟨e,fun x => ?_⟩
  change (if l = 1 ∨ e x = 1 ∨ e x = l then (1 : (ZMod p)ˣ) else -1) =
    (if k = 1 ∨ x = 1 ∨ x = k then 1 else -1)
  have iff : e x = l ↔ x = k := by rw [← ek,e.injective.eq_iff]
  simp [hk,hl,iff]

/-- Every independent pair of signs is attained exactly once. -/
theorem signs (hp : 5 ≤ p) (x y : K) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Bijective (fun f : K →* (ZMod p)ˣ => (decide (f x = 1),decide (f y = 1))) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [count hp]⟩
  intro f g he
  have aux (z : K) (hz : decide (f z = 1) = decide (g z = 1)) : f z = g z := by
    have iff : f z = 1 ↔ g z = 1 := by simpa using hz
    by_cases a : f z = 1
    · exact a.trans (iff.mp a).symm
    exact ((sign f z).resolve_left a).trans ((sign g z).resolve_left (mt iff.mpr a)).symm
  have fx := aux x (congrArg Prod.fst he)
  have fy := aux y (congrArg Prod.snd he)
  apply MonoidHom.ext
  intro z
  by_cases h : z = 1
  · simp [h]
  by_cases a : z = x
  · exact a.symm ▸ fx
  by_cases b : z = y
  · exact b.symm ▸ fy
  rw [IsKleinFour.eq_mul_of_ne_all hx hy hxy h a b,map_mul,map_mul,fx,fy]

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Klein
