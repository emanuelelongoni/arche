import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Elements
import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Dihedral
import Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Classes

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Subgroups
open Arche.Lessons.Linear.AffineLineSubgroups Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine Subgroup
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Finite (G 5) := Nat.finite_of_card_ne_zero (by rw [allSize]; decide)
local notation "A" => G 5
local notation "F" => ZMod 5
local notation "U" => (ZMod 5)ˣ
local notation "D" => liftU (rootsU 5 2)

def u : U := ⟨2,3,by decide,by decide⟩
def v : U := ⟨4,4,by decide,by decide⟩
def B (k : F) := zpowers (f v k)
def S (x : F) := (MulAction.stabilizer (Equiv.Perm F) x).comap perm

lemma memS (x : F) (g : A) : g ∈ S x ↔ perm g x = x := Iff.rfl

lemma cardS (x : F) : Nat.card (S x) = 4 := by
  let e : S x ≃ U :=
    { toFun := fun g => g.val.right
      invFun := fun c => ⟨f c (x-c.val*x),by
        change c.val*x+(x-c.val*x)=x
        ring⟩
      left_inv := by
        intro g
        apply Subtype.ext
        refine SemidirectProduct.ext ?_ rfl
        have he : g.val.right.val*x+g.val.left.toAdd=x := g.property
        apply Multiplicative.toAdd.injective
        change x-g.val.right.val*x=g.val.left.toAdd
        exact sub_eq_of_eq_add' he.symm
      right_inv := fun c => rfl }
  exact (Nat.card_congr e).trans units

lemma ordU : orderOf u = 4 := by
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide,by intro m h hm; interval_cases m <;> decide⟩

lemma ordV (k : F) : orderOf (f v k) = 2 := by
  rw [(point v k (by decide)).2.2]
  exact orderOf_eq_prime (by decide) (by decide)

lemma cardB (k : F) : Nat.card (B k) = 2 := (Nat.card_zpowers _).trans (ordV k)

lemma memB (k : F) (g : A) : g ∈ B k ↔ g = 1 ∨ g = f v k := by
  classical
  unfold B
  rw [mem_zpowers_iff_mem_range_orderOf,ordV]
  simp [show Finset.range 2 = {0,1} by decide]

lemma injB : Function.Injective B := by
  intro k l e
  have h : f v k ∈ B l := e ▸ (mem_zpowers (f v k) : f v k ∈ B k)
  rcases (memB _ _).mp h with a|a
  · exact False.elim ((by decide : v ≠ 1) (congrArg mult a))
  · exact congrArg (fun g : A => g.left.toAdd) a

lemma generator (c : U) (k : F) (hc : c ≠ 1) :
    zpowers (f c k) ≤ S (fixed c k) ∧
    (zpowers (f c k) = S (fixed c k) ↔ orderOf c = 4) := by
  have h := point c k hc
  have le : zpowers (f c k) ≤ S (fixed c k) := zpowers_le.mpr ((h.1 _).mpr rfl)
  have e := (Nat.card_zpowers (f c k)).trans h.2.2
  exact ⟨le,fun a => e.symm.trans ((by rw [a] : Nat.card (zpowers (f c k)) = Nat.card (S (fixed c k))).trans (cardS _)),
    fun a => eq_of_le_of_card_ge le (by rw [cardS,e,a])⟩

lemma cyclicS (x : F) : IsCyclic (S x) := by
  have h : f u (x-u.val*x) ∈ S x := by
    change u.val*x+(x-u.val*x)=x
    ring
  have e := ((point u (x-u.val*x) (by decide)).1 x).mp h
  exact (S x).isCyclic_iff_exists_zpowers_eq.mpr
    ⟨_,((generator u (x-u.val*x) (by decide)).2.mpr ordU).trans (congrArg S e.symm)⟩

lemma injS : Function.Injective S := by
  intro x y e
  let k := x-u.val*x
  have h : f u k ∈ S x := by change u.val*x+(x-u.val*x)=x; ring
  have t := (point u k (by decide)).1
  exact ((t x).mp h).trans ((t y).mp ((memS y _).mp (e ▸ h))).symm

lemma injSmall (H : Subgroup A) (h : Nat.card H = 2 ∨ Nat.card H = 4) :
    Function.Injective (mult.comp H.subtype) := by
  have d : Disjoint H (T 5) := disjoint_of_coprime_natCard (by rw [cardT]; rcases h with h|h <;> rw [h] <;> decide)
  exact (injective_iff_map_eq_one _).mpr fun a ha => Subtype.ext
    (Subgroup.disjoint_def.mp d a.property ha)

lemma four (H : Subgroup A) (h : Nat.card H = 4) : ∃ x, H = S x := by
  have sur : Function.Surjective (mult.comp H.subtype) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨injSmall H (.inr h),h.trans (units (p := 5)).symm⟩).2
  obtain ⟨a,ha⟩ := sur u
  let k := a.val.left.toAdd
  have e : f u k = a.val := SemidirectProduct.ext rfl ha.symm
  have le : zpowers (f u k) ≤ H := zpowers_le.mpr (e.symm ▸ a.property)
  rw [(generator u k (by decide)).2.mpr ordU] at le
  exact ⟨_,(eq_of_le_of_card_ge le (by rw [h,cardS])).symm⟩

lemma other (H : Subgroup A) (h : Nat.card H = 2 ∨ Nat.card H = 4) :
    ∃ g ∈ H, mult g ≠ 1 := by
  obtain ⟨a,ha⟩ := ne_bot_iff_exists_ne_one.mp
    (H.one_lt_card_iff_ne_bot.mp (by omega))
  exact ⟨a.val,a.property,fun e => ha (injSmall H h (e.trans (map_one (mult.comp H.subtype)).symm))⟩

lemma pair (H : Subgroup A) (h : Nat.card H = 2) : ∃ k, H = B k := by
  obtain ⟨g,hg,ne⟩ := other H (.inl h)
  have sq : (mult g)^2 = 1 := by
    have e := H.orderOf_dvd_natCard hg
    rw [h] at e
    rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp e,map_one]
  have e : mult g = v :=
    (by decide : ∀ c : U, c ≠ 1 → c^2 = 1 → c = v) _ ne sq
  have eg : g = f v g.left.toAdd := SemidirectProduct.ext rfl e
  exact ⟨g.left.toAdd,(eq_of_le_of_card_ge (zpowers_le.mpr (eg ▸ hg))
    (by rw [h,Nat.card_zpowers,ordV])).symm⟩

lemma notNormal (H : Subgroup A) (h : Nat.card H = 2 ∨ Nat.card H = 4) : ¬ H.Normal := by
  intro hn
  obtain ⟨g,hg,ne⟩ := other H h
  let c := g.right
  let k := g.left.toAdd
  change f c k ∈ H at hg
  have e := hn.conj_mem _ hg (tr 1)
  rw [shift,mul_one] at e
  have eq : (⟨_,e⟩ : H) = ⟨_,hg⟩ := injSmall H h rfl
  have ee : k + (1-c.val) = k := congrArg (fun a : H => a.val.left.toAdd) eq
  exact ne (Units.ext (sub_eq_zero.mp (add_eq_left.mp ee)).symm)

lemma big (H : Subgroup A) (h : Nat.card H = 5 ∨ Nat.card H = 10) :
    H = T 5 ∨ H = D := by
  have ord (g : A) (hg : g ∈ H) : mult g ^ Nat.card H = 1 := by
    rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hg),map_one]
  rcases h with h|h
  · left
    apply eq_of_le_of_card_ge _ (by rw [h,cardT])
    intro g hg
    have o := ord g hg
    rw [h] at o
    exact (by decide : ∀ c : U, c^5 = 1 → c = 1) _ o
  · right
    apply eq_of_le_of_card_ge _ (by rw [h,F20Dihedral.certificate.2.1])
    intro g hg
    have o := ord g hg
    rw [h] at o
    exact (by decide : ∀ c : U, c^10 = 1 → c^2 = 1) _ o

def Large (H : Subgroup A) := H = ⊥ ∨ H = T 5 ∨ H = D ∨ H = ⊤

lemma classify (H : Subgroup A) : Large H ∨ (∃ k, H = B k) ∨ ∃ x, H = S x := by
  have d := H.card_subgroup_dvd_card
  rw [allSize] at d
  have sizes : Nat.card H = 1 ∨ Nat.card H = 20 ∨ (Nat.card H = 5 ∨ Nat.card H = 10) ∨
      Nat.card H = 2 ∨ Nat.card H = 4 := by
    have z := Nat.le_of_dvd (by decide : 0 < 5*(5-1)) d
    generalize Nat.card H = n at *
    interval_cases n <;> revert d <;> decide
  rcases sizes with h|h|h|h|h
  · exact .inl (.inl (H.eq_bot_of_card_eq h))
  · exact .inl (.inr (.inr (.inr (H.eq_top_of_card_eq (h.trans (allSize (p := 5)).symm)))))
  · rcases big H h with e|e
    · exact .inl (.inr (.inl e))
    · exact .inl (.inr (.inr (.inl e)))
  · exact .inr (.inl (pair H h))
  · exact .inr (.inr (four H h))

lemma normal (H : Subgroup A) : H.Normal ↔ Large H := by
  constructor
  · intro h
    rcases classify H with l|⟨k,rfl⟩|⟨x,rfl⟩
    · exact l
    · exact (notNormal _ (.inl (cardB k)) h).elim
    · exact (notNormal _ (.inr (cardS x)) h).elim
  · rintro (rfl|rfl|rfl|rfl) <;> infer_instance

lemma census : Nat.card (Subgroup A) = 14 ∧ {H : Subgroup A | H.Normal}.ncard = 4 := by
  let w : Fin 4 → Subgroup A := ![⊥,T 5,D,⊤]
  have sizes (i : Fin 4) : Nat.card (w i) = ![1,5,10,20] i := by
    fin_cases i
    · exact card_bot
    · exact cardT
    · exact F20Dihedral.certificate.2.1
    · exact card_top.trans allSize
  have inj : Function.Injective w := by
    intro i j e
    have q : Nat.card (w i) = Nat.card (w j) := by rw [e]
    rw [sizes,sizes] at q
    exact (by decide : ∀ i j : Fin 4, ![1,5,10,20] i = ![1,5,10,20] j → i = j) i j q
  let N := {H : Subgroup A | H.Normal}
  have nw : N = Set.range w := by
    ext H
    change H.Normal ↔ _
    rw [normal]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Large,w]
  have fourN : N.ncard = 4 := by rw [nw,Set.ncard_range_of_injective inj,Nat.card_fin]
  have un : (Set.univ : Set (Subgroup A)) = N ∪ (Set.range B ∪ Set.range S) := by
    symm
    apply Set.eq_univ_of_forall
    intro H
    rcases classify H with l|⟨k,rfl⟩|⟨x,rfl⟩
    · exact .inl ((normal H).mpr l)
    · exact .inr (.inl ⟨k,rfl⟩)
    · exact .inr (.inr ⟨x,rfl⟩)
  have sep : Disjoint N (Set.range B ∪ Set.range S) := by
    rw [Set.disjoint_left]
    rintro H h (⟨k,rfl⟩|⟨x,rfl⟩)
    · exact notNormal _ (.inl (cardB k)) h
    · exact notNormal _ (.inr (cardS x)) h
  have d : Disjoint (Set.range B) (Set.range S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k,rfl⟩ ⟨x,e⟩
    have z := cardS x
    rw [e,cardB] at z
    contradiction
  refine ⟨?_,fourN⟩
  rw [← Set.ncard_univ,un,Set.ncard_union_eq sep,fourN,Set.ncard_union_eq d,
    Set.ncard_range_of_injective injB,Set.ncard_range_of_injective injS,Nat.card_zmod]

theorem certificate :
    F20Elements.Claim ∧ F20Classes.Claim ∧ F20Dihedral.Claim ∧
    (∀ c : U, ∀ k : F, c ≠ 1 → zpowers (f c k) ≤ S (fixed c k) ∧
      (zpowers (f c k) = S (fixed c k) ↔ orderOf c = 4)) ∧
    v.val = 4 ∧ (∀ k, Nat.card (B k) = 2 ∧ ∀ g, g ∈ B k ↔ g = 1 ∨ g = f v k) ∧
    Function.Injective B ∧ Function.Injective S ∧
    (∀ x, Nat.card (S x) = 4 ∧ IsCyclic (S x) ∧ ∀ g, g ∈ S x ↔ perm g x = x) ∧
    Nat.card (T 5) = 5 ∧
    (∀ H : Subgroup A, Large H ∨ (∃ k, H = B k) ∨ ∃ x, H = S x) ∧
    (∀ H : Subgroup A, H.Normal ↔ Large H) ∧
    Nat.card (Subgroup A) = 14 ∧ {H : Subgroup A | H.Normal}.ncard = 4 :=
  ⟨F20Elements.certificate,F20Classes.certificate,F20Dihedral.certificate,generator,rfl,
    fun k => ⟨cardB k,memB k⟩,injB,injS,fun x => ⟨cardS x,cyclicS x,memS x⟩,
    cardT,classify,normal,census⟩

end
end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.F20Subgroups
