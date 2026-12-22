import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace Arche.Lessons.Products.DihedralRecognition
open Multiplicative
abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev flipBit : C 2 := ofAdd 1

lemma bits (j : C 2) : j = 1 ∨ j = flipBit :=
  ((by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) j.toAdd).imp
    (fun h => toAdd.injective h) (fun h => toAdd.injective h)

def inversion (n : ℕ) : MulAut (C n) where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

def action (n : ℕ) : C 2 →* MulAut (C n) where
  toFun j := if j = 1 then 1 else inversion n
  map_one' := by simp
  map_mul' j k := by
    rcases bits j with rfl|rfl <;> rcases bits k with rfl|rfl <;>
      simp [show flipBit * flipBit = 1 by decide, show flipBit ≠ 1 by decide]
    ext x
    exact (inv_inv x).symm

abbrev P (n : ℕ) := C n ⋊[action n] C 2

variable {G : Type*} [Group G] {n : ℕ}

def reflection (s : G) (sq : s*s = 1) : C 2 →* G where
  toFun j := if j = 1 then 1 else s
  map_one' := by simp
  map_mul' j k := by
    rcases bits j with rfl|rfl <;> rcases bits k with rfl|rfl <;>
      simp [show flipBit * flipBit = 1 by decide, show flipBit ≠ 1 by decide,sq]

-- s1 and s6: all translations come from powers of the unit translation.
lemma translations (ρ : G →* Equiv.Perm (ZMod n)) (faith : Function.Injective ρ)
    (r : G) (rot : ∀ x, ρ r x = x + 1) :
    ∃ a : C n →* G, (∀ i x, ρ (a i) x = x + i.toAdd) ∧
      (∀ k : ℤ, a (ofAdd (k : ZMod n)) = r ^ k) ∧ a.range = Subgroup.zpowers r := by
  have shift (k : ℤ) (x : ZMod n) : ρ (r ^ k) x = x + k := by
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, ih, rot]
      push_cast
      abel
    | pred k ih =>
      have e : ρ (r ^ (-↑k - 1 : ℤ)) (ρ r (x-1)) = ρ (r ^ (-↑k : ℤ)) (x-1) := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, ← zpow_add_one, sub_add_cancel]
      rw [rot, sub_add_cancel, ih] at e
      rw [e]
      push_cast
      abel
  choose t ht using (fun i : C n => ZMod.intCast_surjective i.toAdd)
  have eval (i : C n) (x) : ρ (r ^ t i) x = x + i.toAdd := by rw [shift,ht]
  let a : C n →* G :=
    { toFun := fun i => r ^ t i
      map_one' := by
        apply faith
        ext x
        rw [eval, map_one ρ]
        simp
      map_mul' := by
        intro i j
        apply faith
        ext x
        rw [eval,map_mul ρ,Equiv.Perm.mul_apply,eval,eval,toAdd_mul]
        abel }
  have power (k : ℤ) : a (ofAdd (k : ZMod n)) = r ^ k := by
    apply faith
    ext x
    exact (eval _ x).trans (shift k x).symm
  refine ⟨a,eval,power,?_⟩
  ext g
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨t i,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,power k⟩


def Small (m : ℕ) := ∃ e : P m ≃* C m × C 2, ∀ x, e x = (x.left,x.right)

-- s5
lemma small (m : ℕ) (triv : ∀ x : ZMod m, -x = x) : Small m := by
  have act (j : C 2) (x : C m) : action m j x = x := by
    rcases bits j with rfl|rfl
    · rw [map_one]; rfl
    · change (if flipBit = 1 then (1 : MulAut (C m)) else inversion m) x = x
      rw [ite_eq_right (show flipBit ≠ 1 by decide)]
      exact toAdd.injective (triv x.toAdd)
  refine ⟨{ toEquiv := SemidirectProduct.equivProd, map_mul' := ?_ }, fun _ => rfl⟩
  intro x y
  exact Prod.ext (congrArg (x.left * ·) (act x.right y.left)) rfl

theorem recognition (ρ : G →* Equiv.Perm (ZMod n)) (faith : Function.Injective ρ)
    (r s : G) (rot : ∀ x, ρ r x = x + 1) (ref : ∀ x, ρ s x = -x)
    (size : n = 0 ∨ 3 ≤ n)
    (count : n ≠ 0 → Nat.card G = 2*n)
    (forms : n = 0 → ∀ g, ∃ i : ZMod n, (∀ x, ρ g x = x+i) ∨ (∀ x, ρ g x = -x+i)) :
    orderOf r = n ∧ orderOf s = 2 ∧ s ∉ Subgroup.zpowers r ∧ s*r*s⁻¹ = r⁻¹ ∧
    (Subgroup.zpowers r).index = 2 ∧ (Subgroup.zpowers r).Normal ∧
    (Subgroup.zpowers r).IsComplement' (Subgroup.zpowers s) ∧
    (∃ e : P n ≃* G, (∀ (k : ℤ) (j : C 2),
      e ⟨ofAdd (k : ZMod n),j⟩ = r^k * (if j = 1 then 1 else s)) ∧
      ∀ x y : P n, e x * e y = e ⟨x.left * action n x.right y.left,x.right*y.right⟩) ∧
    (n ≠ 0 → ∀ i : ℕ, orderOf (r^i) = n / i.gcd n ∧ orderOf (r^i*s) = 2) ∧ Small 1 ∧ Small 2 := by
  -- s1
  obtain ⟨a,eval,power,ar⟩ := translations ρ faith r rot
  have ai : Function.Injective a := by
    intro i j h
    apply toAdd.injective
    simpa only [eval,zero_add] using congrArg (fun g => ρ g 0) h
  have gen : a (ofAdd 1) = r := by simpa using power 1
  have ro : orderOf r = n := by
    rw [← gen, orderOf_injective a ai, orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]
  have sq : s*s = 1 := by
    apply faith
    ext x
    rw [map_mul,Equiv.Perm.mul_apply,ref,ref,neg_neg,map_one ρ]
    rfl
  have ne : s ≠ 1 := by
    intro h
    have e := ref 1
    rw [h,map_one ρ] at e
    have bad : (-1 : ZMod n) = 1 := e.symm
    rcases size with h0|h3
    · rw [h0] at bad
      change (-1 : ℤ) = 1 at bad
      contradiction
    · have : Fact (2 < n) := ⟨h3⟩
      exact ZMod.neg_one_ne_one bad
  have so : orderOf s = 2 := orderOf_eq_prime (by rw [pow_two]; exact sq) ne
  have outside : s ∉ a.range := by
    rintro ⟨i,h⟩
    have u := eval i 0
    rw [h,ref,neg_zero,zero_add] at u
    have hi : i = 1 := toAdd.injective u.symm
    rw [hi,map_one] at h
    exact ne h.symm
  have move (i) : s * a i = a i⁻¹ * s := by
    apply faith
    ext x
    rw [map_mul ρ,map_mul ρ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ref,eval,eval,ref,toAdd_inv]
    abel
  have rel : s*r*s⁻¹ = r⁻¹ := by rw [← gen,move,map_inv,mul_inv_cancel_right]
  let b := reflection s sq
  have bf : b flipBit = s := by
    change (if flipBit = 1 then 1 else s) = s
    simp [show flipBit ≠ 1 by decide]
  have bi : Function.Injective b := by
    intro i j h
    rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
      simp only [map_one b,bf] at h <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  have br : b.range = Subgroup.zpowers s := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨_,bf⟩)
    rintro _ ⟨j,rfl⟩
    rcases bits j with rfl|rfl
    · rw [map_one]; exact Subgroup.one_mem _
    · rw [bf]; exact Subgroup.mem_zpowers _
  have dis : Disjoint a.range b.range := by
    apply disjoint_iff.mpr
    apply bot_unique
    rintro _ ⟨ha,⟨j,rfl⟩⟩
    rcases bits j with rfl|rfl
    · exact Subgroup.mem_bot.mpr (map_one b)
    · rw [bf] at ha
      exact (outside ha).elim
  have rule (j i) : b j * a i = a (action n j i) * b j := by
    rcases bits j with rfl|rfl
    · rw [map_one b,map_one,one_mul,mul_one]; rfl
    · rw [bf]
      have h : action n flipBit = inversion n := by
        change (if flipBit = 1 then 1 else inversion n) = _
        simp [show flipBit ≠ 1 by decide]
      rw [h]
      exact move i
  have ac : Nat.card a.range = n := by rw [ar,Nat.card_zpowers,ro]
  have bc : Nat.card b.range = 2 := by rw [br,Nat.card_zpowers,so]



  -- s2: the product law, before relabelling the two factors in s3.
  let word (x : P n) := a x.left * b x.right
  have mul (x y : P n) : word (x*y) = word x * word y := by
    change a (x.left * action n x.right y.left) * b (x.right*y.right) =
      a x.left * b x.right * (a y.left * b y.right)
    rw [map_mul a,map_mul b,← mul_assoc, mul_assoc (a x.left) (a _), ← rule]
    simp only [mul_assoc]
  let labels : P n ≃ a.range × b.range :=
    SemidirectProduct.equivProd.trans ((MonoidHom.ofInjective ai).toEquiv.prodCongr
      (MonoidHom.ofInjective bi).toEquiv)
  have inj : Function.Injective word :=
    (Subgroup.mul_injective_of_disjoint dis).comp labels.injective
  have decomposition : a.range.index = 2 ∧ a.range.Normal ∧
      a.range.IsComplement' b.range := by
    by_cases hz : n = 0
    · -- s6: the sign is the second label of an affine map.
      have onto : Function.Surjective word := by
        intro g
        obtain ⟨i,hi|hi⟩ := forms hz g
        · refine ⟨⟨ofAdd i,1⟩,faith ?_⟩
          ext x
          change ρ (a (ofAdd i) * b 1) x = ρ g x
          rw [map_one b,mul_one,eval,hi]; rfl
        · refine ⟨⟨ofAdd i,flipBit⟩,faith ?_⟩
          ext x
          change ρ (a (ofAdd i) * b flipBit) x = ρ g x
          rw [bf,map_mul ρ,Equiv.Perm.mul_apply,eval,ref,hi]; rfl
      choose rep hr using (show ∀ g, ∃ x, word x = g from onto)
      have back (x) : rep (word x) = x := inj (hr _)
      let sign : G →* C 2 :=
        { toFun := fun g => (rep g).right
          map_one' := by
            have u : word 1 = 1 := by change a 1 * b 1 = 1; simp
            rw [← u,back]; rfl
          map_mul' := by
            intro g h
            obtain ⟨x,rfl⟩ := onto g
            obtain ⟨y,rfl⟩ := onto h
            rw [← mul,back,back,back]; rfl }
      have signWord (x) : sign (word x) = x.right := congrArg SemidirectProduct.right (back x)
      have sur : Function.Surjective sign := fun j => ⟨word ⟨1,j⟩,signWord _⟩
      have ker : sign.ker = a.range := by
        ext g
        obtain ⟨x,rfl⟩ := onto g
        rw [MonoidHom.mem_ker, signWord]
        constructor
        · intro h
          exact ⟨x.left,by simp [word,h]⟩
        · rintro ⟨i,h⟩
          have e : word ⟨i,1⟩ = word x := by
            change a i * b 1 = word x
            rw [map_one,mul_one,h]
          exact congrArg SemidirectProduct.right (inj e).symm
      have idx : a.range.index = 2 := by
        rw [← ker,Subgroup.index_ker,MonoidHom.range_eq_top.mpr sur]
        exact (Nat.card_congr (Subgroup.topEquiv.toEquiv)).trans
          ((Nat.card_congr (toAdd : C 2 ≃ ZMod 2)).trans (by simp))
      refine ⟨idx,ker ▸ sign.normal_ker,Subgroup.mul_injective_of_disjoint dis,?_⟩
      intro g
      obtain ⟨x,h⟩ := onto g
      exact ⟨labels x,h⟩
    · -- s1, s2: index two, then the finite criterion.
      have card := count hz
      have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; exact mul_ne_zero (by decide) hz)
      have idx : a.range.index = 2 := by
        have h := a.range.card_mul_index
        rw [ac,card,Nat.mul_comm 2] at h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) h
      exact ⟨idx,Subgroup.normal_of_index_eq_two idx,
        Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [ac,bc,card,Nat.mul_comm]) dis⟩
  -- s3: recognition by bijective multiplication on the relabelled factors.
  obtain ⟨idx,normal,comp⟩ := decomposition
  have bij : Function.Bijective word := comp.comp labels.bijective
  let e : P n ≃* G := { toEquiv := Equiv.ofBijective word bij, map_mul' := mul }
  rw [← ar,← br]
  refine ⟨ro,so,outside,rel,idx,normal,comp,⟨e,?_,fun x y => (mul x y).symm⟩,?_,
    small 1 (by decide),small 2 (by decide)⟩
  · intro k j
    change a (ofAdd (k : ZMod n)) * b j = _
    rw [power]; rfl
  -- s4
  · intro hn i
    constructor
    · by_cases hi : i = 0
      · subst i
        simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
      rw [orderOf_pow' _ hi,ro,Nat.gcd_comm]
    · have eq : a (ofAdd ((i : ℤ) : ZMod n)) = r^i := by rw [power,zpow_natCast]
      rw [← eq]
      apply orderOf_eq_prime
      · rw [pow_two,mul_assoc,← mul_assoc s,move,map_inv,mul_assoc _ s,sq,mul_one,mul_inv_cancel]
      · intro h
        exact outside ⟨_,(map_inv a _).trans (eq_inv_of_mul_eq_one_right h).symm⟩

#print axioms recognition
end Arche.Lessons.Products.DihedralRecognition
