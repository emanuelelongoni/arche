import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.Four
noncomputable section

abbrev C := Multiplicative (ZMod 4)
abbrev B := Multiplicative (ZMod 2)
abbrev V := B × B
variable {G : Type*} [Group G]

lemma ccard : Nat.card C = 4 := by
  change Nat.card (ZMod 4) = 4
  rw [Nat.card_eq_fintype_card,ZMod.card]

lemma vcard : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide

lemma cyclic (h : Nat.card G = 4) (a : G) (ha : orderOf a = 4) : Nonempty (G ≃* C) := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  have := isCyclic_of_orderOf_eq_card a (ha.trans h.symm)
  exact ⟨mulEquivOfCyclicCardEq (h.trans ccard.symm)⟩

lemma distinct : ¬ Nonempty (C ≃* V) := by
  rintro ⟨e⟩
  let x : C := Multiplicative.ofAdd 1
  have o : orderOf (e x) = 4 := (e.orderOf_eq _).trans (ZMod.addOrderOf_one 4)
  have s : ∀ v : V, v^2 = 1 := by decide
  have d := orderOf_dvd_iff_pow_eq_one.mpr (s (e x))
  rw [o] at d
  omega

def Classification (G : Type*) [Group G] :=
  Xor (Nonempty (G ≃* C)) (Nonempty (G ≃* V)) ∧ ∀ x y : G, x*y = y*x

lemma finish (choice : Nonempty (G ≃* C) ∨ Nonempty (G ≃* V)) : Classification G := by
  have neq (a : Nonempty (G ≃* C)) (b : Nonempty (G ≃* V)) :=
    distinct (a.elim fun f => b.elim fun g => ⟨f.symm.trans g⟩)
  constructor
  · unfold Xor
    tauto
  · intro x y
    rcases choice with w|w <;> obtain ⟨e⟩ := w <;> apply e.injective <;> rw [map_mul,map_mul,mul_comm]

lemma pair (h : Nat.card G = 4) : ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  classical
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a,ha⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card G) 1
  by_contra! no
  have eq : ({a,1} : Finset G) = Finset.univ := by
    ext x
    simp
    by_cases hx : x = 1
    · exact Or.inr hx
    · exact Or.inl (no a x ha hx).symm
  have := congrArg Finset.card eq
  simp [ha,h] at this

lemma cover (h : Nat.card G = 4) {a b c : G}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ x, x = 1 ∨ x = a ∨ x = b ∨ x = c := by
  classical
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h
  have eq : ({a,b,c,1} : Finset G) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ha,hb,hc,ab,ac,bc,h])
  intro x
  have hx : x ∈ ({a,b,c,1} : Finset G) := eq.symm ▸ Finset.mem_univ _
  simp at hx
  tauto

structure Table (a b c : G) : Prop where
  all : ∀ x, x = 1 ∨ x = a ∨ x = b ∨ x = c
  aa : a*a = 1
  bb : b*b = 1
  cc : c*c = 1
  ab : a*b = c
  ba : b*a = c
  ac : a*c = b
  ca : c*a = b
  bc : b*c = a
  cb : c*b = a

def X : V := (Multiplicative.ofAdd 1,1)
def Y : V := (1,Multiplicative.ofAdd 1)
def Z : V := (Multiplicative.ofAdd 1,Multiplicative.ofAdd 1)

lemma klein (h : Nat.card G = 4) {a b c : G} (t : Table a b c) : Nonempty (G ≃* V) := by
  let f : V → G := fun v => if v = 1 then 1 else if v = X then a else if v = Y then b else c
  have e : f 1 = 1 := by simp [f]
  have x : f X = a := by simp [f,show X ≠ 1 by decide]
  have y : f Y = b := by simp [f,show Y ≠ 1 by decide,show Y ≠ X by decide]
  have z : f Z = c := by simp [f,show Z ≠ 1 by decide,show Z ≠ X by decide,show Z ≠ Y by decide]
  have s : Function.Surjective f := by
    intro g
    rcases t.all g with rfl|rfl|rfl|rfl
    · exact ⟨_,e⟩
    · exact ⟨_,x⟩
    · exact ⟨_,y⟩
    · exact ⟨_,z⟩
  have u : Table X Y Z := by constructor <;> decide
  have m : ∀ v w, f (v*w) = f v*f w := by
    intro v w
    rcases u.all v with rfl|rfl|rfl|rfl <;> rcases u.all w with rfl|rfl|rfl|rfl <;>
      simp only [one_mul,mul_one,u.aa,u.bb,u.cc,u.ab,u.ba,u.ac,u.ca,u.bc,u.cb,e,x,y,z,
        t.aa,t.bb,t.cc,t.ab,t.ba,t.ac,t.ca,t.bc,t.cb]
  let F : V →* G := ⟨⟨f,e⟩,m⟩
  exact ⟨(MulEquiv.ofBijective F
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨s,vcard.trans h.symm⟩)).symm⟩

lemma largest (h : Nat.card G = 4) :
    ∃ a : G, (orderOf a = 2 ∨ orderOf a = 4) ∧ ∀ g : G, orderOf g ≤ orderOf a := by
  classical
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  let := Fintype.ofFinite G
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ orderOf
    (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
  have maxa := fun g => ha g (Finset.mem_univ _)
  obtain ⟨x,_,hx,_⟩ := pair h
  have nx := mt orderOf_eq_one_iff.mp hx
  have pos := orderOf_pos x
  have mx := maxa x
  have d := orderOf_dvd_natCard a
  rw [h] at d
  refine ⟨a,?_,maxa⟩
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp d
  interval_cases i
  · have one : orderOf a = 1 := he
    omega
  · exact Or.inl he
  · exact Or.inr he

lemma squareTable (h : Nat.card G = 4) (s : ∀ x : G, x*x = 1) :
    Nonempty (G ≃* V) := by
  have inv (x : G) : x = x⁻¹ := mul_eq_one_iff_eq_inv.mp (s x)
  have comm (x y : G) : x*y = y*x := by
    calc
      _ = (x*y)⁻¹ := inv _
      _ = _ := by rw [mul_inv_rev,←inv x,←inv y]
  obtain ⟨a,b,ha,hb,ab⟩ := pair h
  have hc : a*b ≠ 1 := fun e => ab ((mul_eq_one_iff_eq_inv.mp e).trans (inv b).symm)
  have ac : a ≠ a*b := fun e => hb (mul_eq_left.mp e.symm)
  have bc : b ≠ a*b := fun e => ha (mul_eq_right.mp e.symm)
  have p : a*(a*b) = b := by rw [←mul_assoc,s,one_mul]
  have q : a*b*b = a := by rw [mul_assoc,s,mul_one]
  exact klein h (a := a) (b := b) (c := a*b)
    ⟨cover h ha hb hc ab ac bc,s _,s _,s _,rfl,comm _ _,p,(comm _ _).trans p,
     (comm _ _).trans q,q⟩

theorem four {G : Type*} [Group G] (h : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  obtain ⟨a,ha,ma⟩ := largest h
  rcases ha with ha|ha
  · right
    apply squareTable h
    intro g
    have le := (ma g).trans_eq ha
    have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
    have pos := orderOf_pos g
    rw [←sq,←orderOf_dvd_iff_pow_eq_one]
    interval_cases orderOf g <;> decide
  · exact Or.inl (cyclic h a ha)

theorem certificate (h : Nat.card G = 4) : Classification G := finish (four h)

end
end Arche.Lessons.Astra.ClassificationOrdersUpTo1.Four
