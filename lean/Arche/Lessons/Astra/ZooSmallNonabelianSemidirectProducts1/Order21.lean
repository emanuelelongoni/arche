import Mathlib

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Order21

open Subgroup
open scoped commutatorElement

abbrev F := ZMod 7
abbrev J := ZMod 3

def c (j : J) : F := 2^j.val
private lemma cadd : ∀ i j, c (i+j) = c i * c j := by decide

structure G where
  i : F
  j : J
  deriving DecidableEq, Fintype

instance : Group G where
  one := ⟨0,0⟩
  mul x y := ⟨x.i + c x.j * y.i,x.j+y.j⟩
  inv x := ⟨-c (-x.j)*x.i,-x.j⟩
  one_mul x := by change G.mk (0 + 1 * x.i) (0 + x.j) = x; simp
  mul_one x := by change G.mk (x.i + c x.j * 0) (x.j+0) = x; simp
  inv_mul_cancel x := by
    change G.mk (-c (-x.j)*x.i + c (-x.j)*x.i) (-x.j+x.j) = ⟨0,0⟩
    simp
  mul_assoc x y z := by
    change G.mk (x.i + c x.j * y.i + c (x.j + y.j) * z.i) (x.j+y.j+z.j) =
      G.mk (x.i + c x.j * (y.i + c y.j * z.i)) (x.j+(y.j+z.j))
    rw [cadd, mul_add, mul_assoc, add_assoc, add_assoc]

def a : G := ⟨1,0⟩
def b : G := ⟨0,1⟩

def apply (g : G) (t : F) : F := c g.j*t + g.i
private lemma comp (g h : G) (t : F) : apply (g*h) t = apply g (apply h t) := by
  change c (g.j+h.j)*t + (g.i + c g.j*h.i) = c g.j*(c h.j*t+h.i)+g.i
  rw [cadd]
  ring

def perm : G →* Equiv.Perm F where
  toFun g := { toFun := apply g
               invFun := apply g⁻¹
               left_inv := fun t => by rw [← comp,inv_mul_cancel]; change 1*t+0 = t; simp
               right_inv := fun t => by rw [← comp,mul_inv_cancel]; change 1*t+0 = t; simp }
  map_one' := by ext t; change 1*t+0 = t; simp
  map_mul' g h := by ext t; exact comp g h t

private lemma faithful : Function.Injective perm := by
  have f : ∀ g h, apply g 0 = apply h 0 → apply g 1 = apply h 1 → g = h := by decide +kernel
  exact fun g h e => f g h (congrArg (· 0) e) (congrArg (· 1) e)

theorem coordinates : ∀ (i : F) (j : J), a^i.val*b^j.val = G.mk i j := by decide +kernel

theorem image : perm.range = closure {perm a,perm b} := by
  apply le_antisymm
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [← coordinates,map_mul,map_pow,map_pow]
    apply Subgroup.mul_mem
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact ⟨_,rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨_,hx.symm⟩

def o (g : G) : ℕ := if g = 1 then 1 else if g.j = 0 then 7 else 3

theorem orders (g : G) : orderOf g = o g := by
  unfold o
  split_ifs with h k
  · rw [h,orderOf_one]

  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime ((by decide +kernel : ∀ x : G, x.j = 0 → x^7 = 1) g k) h
  · exact orderOf_eq_prime ((by decide +kernel : ∀ x : G, x.j ≠ 0 → x^3 = 1) g k) h

lemma card : Nat.card G = 21 := by rw [Nat.card_eq_fintype_card]; decide

noncomputable def countOrder (n : ℕ) : ℕ := Nat.card {g : G // orderOf g = n}

lemma counts : countOrder 1 = 1 ∧ countOrder 3 = 14 ∧ countOrder 7 = 6 := by
  unfold countOrder
  simp only [orders, Nat.card_eq_fintype_card]
  decide +kernel

/-- Conjugating translations scales the displacement. Conjugating by translations
moves the intercept through the whole field when the multiplier differs from one. -/
theorem conjugate : (∀ (g : G) (t : F), g * ⟨t,0⟩ * g⁻¹ = G.mk (c g.j*t) 0) ∧
    (∀ (g : G) (t : F), G.mk t 0 * g * (G.mk t 0)⁻¹ =
      G.mk (g.i + (1-c g.j)*t) g.j) ∧
    (∀ g h : G, (g*h*g⁻¹).j = h.j) := by decide +kernel

def blocks : Fin 5 → Finset G :=
  ![{1}, {a,a^2,a^4}, {a^3,a^5,a^6},
    Finset.univ.image (fun i : F => G.mk i 1),
    Finset.univ.image (fun i : F => G.mk i 2)]

def reps : Fin 5 → G := ![1,a,a^3,b,b^2]

theorem classes : (∀ k, conjugatesOf (reps k) = (blocks k : Set G)) ∧
    (∀ g, ∃! k, g ∈ blocks k) ∧
    (∀ k, (blocks k).card = ![1,3,3,7,7] k) := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro k
    ext g
    change IsConj (reps k) g ↔ g ∈ blocks k
    rw [isConj_iff]
    revert g k
    decide +kernel
  · simp only [ExistsUnique]
    decide +kernel

theorem centre : center G = ⊥ := by
  ext x
  rw [mem_center_iff,mem_bot]
  revert x
  decide +kernel

abbrev A := zpowers a
def B (i : F) := zpowers (G.mk i 1)

lemma cardA : Nat.card A = 7 := (Nat.card_zpowers _).trans ((orders a).trans rfl)

lemma cardB (i : F) : Nat.card (B i) = 3 := by
  unfold B
  rw [Nat.card_zpowers,orders]
  exact (by decide : ∀ i, o ⟨i,1⟩ = 3) i

lemma memA (x : G) : x ∈ A ↔ x.j = 0 := by
  rw [mem_zpowers_iff_mem_range_orderOf,orders]
  revert x
  decide +kernel

lemma memB (i : F) (x : G) : x ∈ B i ↔ perm x (-i) = -i := by
  unfold B
  rw [mem_zpowers_iff_mem_range_orderOf,orders]
  revert x i
  decide +kernel

lemma injB : Function.Injective B := by
  intro i j e
  have h : G.mk i 1 ∈ B j := e ▸ (mem_zpowers (G.mk i 1) : G.mk i 1 ∈ B i)
  exact (by decide : ∀ i j : F, perm (G.mk i 1) (-j) = -j → i = j) i j ((memB j _).mp h)

lemma classify (H : Subgroup G) : H = ⊥ ∨ H = A ∨ H = ⊤ ∨ ∃ i, H = B i := by
  have d := H.card_subgroup_dvd_card
  rw [card] at d
  have sizes : Nat.card H = 1 ∨ Nat.card H = 7 ∨ Nat.card H = 21 ∨ Nat.card H = 3 := by
    have z := Nat.le_of_dvd (by decide : 0 < 21) d
    generalize Nat.card H = n at *
    interval_cases n <;> revert d <;> decide
  rcases sizes with h|h|h|h
  · exact Or.inl (H.eq_bot_of_card_eq h)
  · refine Or.inr (Or.inl (eq_of_le_of_card_ge ?_ (by rw [h,cardA])))
    intro x hx
    have dv := H.orderOf_dvd_natCard hx
    rw [orders,h] at dv
    exact (memA x).mpr ((by decide : ∀ x : G, o x ∣ 7 → x.j = 0) x dv)
  · exact Or.inr (Or.inr (Or.inl (H.eq_top_of_card_eq (h.trans card.symm))))
  · have hn : ∃ x ∈ H, x ≠ (1 : G) := by
      by_contra! h'
      have e : H = ⊥ := eq_bot_iff.mpr fun x hx => mem_bot.mpr (h' x hx)
      rw [e,card_bot] at h
      contradiction
    obtain ⟨x,hx,h1⟩ := hn
    have dv := H.orderOf_dvd_natCard hx
    rw [orders,h] at dv
    obtain ⟨ho,i,hi⟩ := (by decide +kernel : ∀ x : G, x ≠ 1 → o x ∣ 3 →
      o x = 3 ∧ ∃ i : F, perm x (-i) = -i) x h1 dv
    have gen : zpowers x = H := eq_of_le_of_card_ge (zpowers_le.mpr hx)
      (by rw [Nat.card_zpowers,orders,ho,h])
    have le : H ≤ B i := gen ▸ zpowers_le.mpr ((memB i x).mpr hi)
    exact .inr (.inr (.inr ⟨i,eq_of_le_of_card_ge le (by rw [h,cardB])⟩))

instance normalA : A.Normal where
  conj_mem x hx g := by
    rw [memA,conjugate.2.2]
    exact (memA x).mp hx

lemma notNormalB (i : F) : ¬ (B i).Normal := by
  intro h
  have e := h.conj_mem _ (mem_zpowers (G.mk i 1) : G.mk i 1 ∈ B i) a
  rw [memB] at e
  exact (by decide +kernel : ∀ i : F, perm (a * G.mk i 1 * a⁻¹) (-i) ≠ -i) i e

lemma normal (H : Subgroup G) : H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤ := by
  constructor
  · intro h
    rcases classify H with h'|h'|h'|⟨i,rfl⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact (notNormalB i h).elim
  · rintro (rfl|rfl|rfl) <;> infer_instance

lemma derived : commutator G = A ∧ Nat.card (G ⧸ A) = 3 ∧ IsCyclic (G ⧸ A) := by
  have q := A.card_eq_card_quotient_mul_card_subgroup
  rw [card,cardA] at q
  have s : Nat.card (G ⧸ A) = 3 := by omega
  have cy := isCyclic_of_prime_card s
  refine ⟨le_antisymm (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
    inferInstance) (zpowers_le.mpr ?_),s,cy⟩
  rw [show a = ⁅b,a⁆ by decide]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem census : Nat.card (Subgroup G) = 10 ∧ {H : Subgroup G | H.Normal}.ncard = 3 := by
  have e : {H : Subgroup G | H.Normal} = {⊥,A,⊤} := Set.ext normal
  have atp : A ≠ ⊤ := by
    intro h
    have he := cardA
    rw [h,card_top,card] at he
    contradiction
  have low : (⊥ : Subgroup G) ∉ ({A,⊤} : Set (Subgroup G)) := by
    rintro (h | h)
    · have he := cardA
      rw [← h,card_bot] at he
      contradiction
    · have he : (⊥ : Subgroup G) = ⊤ := h
      have hi : Nat.card (⊥ : Subgroup G) = 1 := card_bot
      rw [he,card_top,card] at hi
      contradiction
  have three : {H : Subgroup G | H.Normal}.ncard = 3 := by
    rw [e,Set.ncard_insert_of_notMem low,Set.ncard_pair atp]
  have union : (Set.univ : Set (Subgroup G)) = {H : Subgroup G | H.Normal} ∪ Set.range B := by
    ext H
    simp only [Set.mem_univ,true_iff,Set.mem_union,Set.mem_ofPred,Set.mem_range,normal]
    rcases classify H with h|h|h|⟨i,h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr ⟨i,h.symm⟩
  have sep : Disjoint {H : Subgroup G | H.Normal} (Set.range B) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨i,rfl⟩
    exact notNormalB i h
  refine ⟨?_,three⟩
  rw [← Set.ncard_univ,union,Set.ncard_union_eq sep,three,Set.ncard_range_of_injective injB,
    Nat.card_eq_fintype_card,ZMod.card]

theorem certificate :
    Function.Injective perm ∧ perm.range = Subgroup.closure {perm a,perm b} ∧
    Nat.card G = 21 ∧ (∀ i : F, ∀ j : J, a^i.val*b^j.val = G.mk i j ∧
      ∀ t, perm (a^i.val*b^j.val) t = 2^j.val*t+i) ∧
    orderOf a = 7 ∧ orderOf b = 3 ∧ b*a*b⁻¹ = a^2 ∧ b*a = a^2*b ∧
    (∀ g, orderOf g = o g) ∧ (countOrder 1 = 1 ∧ countOrder 3 = 14 ∧ countOrder 7 = 6) ∧
    ((∀ k, conjugatesOf (reps k) = (blocks k : Set G)) ∧
      (∀ g, ∃! k, g ∈ blocks k) ∧ (∀ k, (blocks k).card = ![1,3,3,7,7] k)) ∧
    center G = ⊥ ∧ (commutator G = A ∧ Nat.card (G ⧸ A) = 3 ∧ IsCyclic (G ⧸ A)) ∧
    Nat.card A = 7 ∧ Function.Injective B ∧
    (∀ i, B i = zpowers (a^i.val*b) ∧ Nat.card (B i) = 3 ∧
      ∀ g, g ∈ B i ↔ perm g (-i) = -i) ∧
    (∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ H = ⊤ ∨ ∃ i, H = B i) ∧
    (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤) ∧
    Nat.card (Subgroup G) = 10 ∧ {H : Subgroup G | H.Normal}.ncard = 3 := by
  refine ⟨faithful,image,card,fun i j => ⟨coordinates i j,?_⟩,orders a,orders b,
    by decide,by decide,orders,counts,classes,centre,derived,cardA,injB,
    fun i => ⟨?_,cardB i,memB i⟩,classify,normal,census⟩
  · rw [coordinates]; intro t; rfl
  · have e := coordinates i 1
    change a^i.val*b^1 = _ at e
    rw [pow_one] at e
    rw [e]; rfl

end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Order21
