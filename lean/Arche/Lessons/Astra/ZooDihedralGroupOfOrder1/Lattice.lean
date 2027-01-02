import Mathlib

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Lattice

open DihedralGroup Subgroup

abbrev D := DihedralGroup 4
abbrev I := Fin 10
abbrev R : D := r 1
abbrev S : D := sr 0
abbrev Z : D := R^2

/-- Bottom, half turn, four reflections in the statement's order,
rotations, the two Klein groups, top. -/
def members : I → Finset D := ![
  {1},{1,Z},{1,S},{1,Z*S},{1,R*S},{1,R^3*S},
  {1,R,Z,R^3},{1,Z,S,Z*S},{1,Z,R*S,R^3*S},Finset.univ]

def sizes : I → ℕ := ![1,2,2,2,2,2,4,4,4,8]

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

lemma closed : ∀ i, 1 ∈ members i ∧
    (∀ x ∈ members i, x⁻¹ ∈ members i) ∧
    (∀ x ∈ members i, ∀ y ∈ members i, x*y ∈ members i) := by decide

def H (i : I) : Subgroup D where
  carrier := members i
  one_mem' := (closed i).1
  inv_mem' := (closed i).2.1 _
  mul_mem' := fun hx hy => (closed i).2.2 _ hx _ hy

lemma size (i : I) : Nat.card (H i) = sizes i := by
  change Nat.card (members i) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (by decide : ∀ i, (members i).card = sizes i) i

lemma inj : Function.Injective H := by
  intro i j e
  apply (by decide : ∀ i j, members i = members j → i = j) i j
  exact Finset.ext fun x => show x ∈ H i ↔ x ∈ H j by rw [e]

lemma le (i j : I) : H i ≤ H j ↔ members i ⊆ members j := Iff.rfl

def edges : Finset (I × I) :=
  {(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(1,8),(2,7),(3,7),(4,8),(5,8),
   (6,9),(7,9),(8,9)}

lemma covers (sur : Function.Surjective H) (i j : I) :
    H i ⋖ H j ↔ (i,j) ∈ edges := by
  rw [covBy_iff_wcovBy_and_not_le,wcovBy_iff_le_and_eq_or_eq,sur.forall]
  simp only [le,inj.eq_iff]
  revert i j
  decide

lemma klein {G : Type*} [Group G] (h : Nat.card G = 4) (sq : ∀ g : G, g^2 = 1) :
    IsKleinFour G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨h,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
    (fun g hg => orderOf_eq_prime (sq g) hg)⟩

lemma K (i : I) (hi : i = 7 ∨ i = 8) : IsKleinFour (H i) := by
  apply klein
  · rw [size]
    rcases hi with rfl|rfl <;> rfl
  · intro g
    exact Subtype.ext ((by decide : ∀ i : I, i = 7 ∨ i = 8 → ∀ x ∈ members i, x^2 = 1)
      i hi g g.property)

lemma C : H 6 = zpowers R := by
  symm
  refine eq_of_le_of_card_ge (zpowers_le.mpr (show R ∈ members 6 by decide)) ?_
  rw [size,Nat.card_zpowers,orderOf_r_one]
  exact le_rfl

lemma pairs : ∀ i : I, 1 ≤ i → i ≤ 5 → ∀ x ∈ members i, x ≠ 1 → H i = zpowers x := by
  intro i hi hi' x hx ne
  have e := (by decide : ∀ i : I, 1 ≤ i → i ≤ 5 →
    sizes i = 2 ∧ ∀ x ∈ members i, x^2 = 1) i hi hi'
  symm
  refine eq_of_le_of_card_ge (zpowers_le.mpr hx) ?_
  rw [size,e.1,Nat.card_zpowers,orderOf_eq_prime (e.2 x hx) ne]

lemma Znormal : (H 1).Normal := by
  constructor
  exact (by decide : ∀ x ∈ members 1, ∀ g : D, g*x*g⁻¹ ∈ members 1)

attribute [local instance] Znormal

lemma quotient : IsKleinFour (D ⧸ H 1) := by
  apply klein
  · have h := card_eq_card_quotient_mul_card_subgroup (H 1)
    rw [size,show sizes 1 = 2 by rfl,show Nat.card D = 8 from DihedralGroup.nat_card] at h
    omega
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (H 1) x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((by decide : ∀ g : D, g^2 ∈ members 1) g)

lemma bottom : H 0 = ⊥ := card_eq_one.mp (size 0)
lemma top : H 9 = ⊤ := eq_top_of_card_eq _ ((size 9).trans (DihedralGroup.nat_card (n := 4)).symm)

lemma byOrder (A : Subgroup D) : ∃ i, H i = A := by
  have d := A.card_subgroup_dvd_card
  rw [show Nat.card D = 8 from DihedralGroup.nat_card] at d
  have cases : Nat.card A = 1 ∨ Nat.card A = 2 ∨ Nat.card A = 4 ∨ Nat.card A = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) d
    revert d
    generalize Nat.card A = k at *
    interval_cases k <;> decide
  have two (x : D) (hx : x ∈ A) (ne : x ≠ 1) (sq : x^2 = 1) :
      ∃ i, H i ≤ A ∧ Nat.card (H i) = 2 := by
    obtain ⟨i,hl,hu,hx'⟩ := (by decide : ∀ x : D, x ≠ 1 → x^2 = 1 →
      ∃ i : I, 1 ≤ i ∧ i ≤ 5 ∧ x ∈ members i) x ne sq
    exact ⟨i,by rw [pairs i hl hu x hx' ne]; exact zpowers_le.mpr hx,
      by rw [pairs i hl hu x hx' ne,Nat.card_zpowers,orderOf_eq_prime sq ne]⟩
  have nontr (h : 1 < Nat.card A) : ∃ x : D, x ∈ A ∧ x ≠ 1 := by
    have := Finite.one_lt_card_iff_nontrivial.mp h
    obtain ⟨x,hx⟩ := exists_ne (1 : A)
    exact ⟨x,x.property,fun e => hx (Subtype.ext e)⟩
  rcases cases with h|h|h|h
  · exact ⟨0,bottom.trans (card_eq_one.mp h).symm⟩
  · obtain ⟨x,hx,ne⟩ := nontr (by omega)
    have sq : (⟨x,hx⟩ : A)^2 = 1 := by rw [← h]; exact pow_card_eq_one'
    obtain ⟨i,l,c⟩ := two x hx ne (congrArg Subtype.val sq)
    exact ⟨i,eq_of_le_of_card_ge l (by omega)⟩
  · by_cases q : R ∈ A
    · exact ⟨6,eq_of_le_of_card_ge (by rw [C]; exact zpowers_le.mpr q)
        (by rw [h,size]; exact le_rfl)⟩
    have sq (x : D) (hx : x ∈ A) : x^2 = 1 := by
      rcases (by decide : ∀ x : D, x^2 = 1 ∨ x = R ∨ x⁻¹ = R) x with e|e|e
      · exact e
      · exact (q (e ▸ hx)).elim
      · exact (q (e ▸ A.inv_mem hx)).elim
    obtain ⟨x,hx,ne⟩ := nontr (by omega)
    have neq : ¬ A ≤ zpowers x := by
      intro l
      have c := card_le_of_le l
      rw [h,Nat.card_zpowers,orderOf_eq_prime (sq x hx) ne] at c
      omega
    obtain ⟨y,hy,ny⟩ := Set.not_subset.mp neq
    have ny1 : y ≠ 1 := fun e => ny (e.symm ▸ (zpowers x).one_mem)
    have nxy : x ≠ y := fun e => ny (e ▸ mem_zpowers x)
    have rules : ∀ x y : D, x ≠ 1 → y ≠ 1 → x ≠ y → x^2 = 1 → y^2 = 1 →
        (x*y)^2 = 1 → x*y = y*x ∧ ∃ i : I, (i = 7 ∨ i = 8) ∧
          ∀ z ∈ members i, z = 1 ∨ z = x ∨ z = y ∨ z = x*y := by decide
    obtain ⟨_,i,hi,e⟩ := rules x y ne ny1 nxy (sq _ hx) (sq _ hy) (sq _ (A.mul_mem hx hy))
    refine ⟨i,eq_of_le_of_card_ge ?_ (by rw [h,(K i hi).card_four])⟩
    intro z hz
    rcases e z hz with rfl|rfl|rfl|rfl
    · exact A.one_mem
    · exact hx
    · exact hy
    · exact A.mul_mem hx hy
  · exact ⟨9,top.trans (A.eq_top_of_card_eq (h.trans (DihedralGroup.nat_card (n := 4)).symm)).symm⟩

def normals : Finset I := {0,1,6,7,8,9}

lemma normalByOrder (i : I) : (H i).Normal ↔ i ∈ normals := by
  constructor
  · intro h
    by_contra e
    obtain ⟨x,hx,hn⟩ := (by decide : ∀ i : I, i ∉ normals →
      ∃ x ∈ members i, R*x*R⁻¹ ∉ members i) i e
    exact hn (h.conj_mem x hx R)
  · intro h
    rcases (by decide : ∀ i ∈ normals, i = 0 ∨ i = 1 ∨ i = 9 ∨ sizes i = 4) i h with h|h|h|h
    · rw [h,bottom]; infer_instance
    · rw [h]; exact Znormal
    · rw [h,top]; infer_instance
    · apply normal_of_index_eq_two
      have e := (H i).card_mul_index
      rw [size,h,show Nat.card D = 8 from DihedralGroup.nat_card] at e
      omega

lemma rotations (A : Subgroup D) : ∃ i : I, (i = 0 ∨ i = 1 ∨ i = 6) ∧ A ⊓ H 6 = H i := by
  by_cases h : R ∈ A
  · exact ⟨6,Or.inr (Or.inr rfl),inf_eq_right.mpr (by rw [C]; exact zpowers_le.mpr h)⟩
  have q (x : D) (hx : x ∈ A) (hr : x ∈ H 6) : x = 1 ∨ x = Z := by
    rcases (by decide : ∀ x ∈ members 6, (x = 1 ∨ x = Z) ∨ x = R ∨ x⁻¹ = R) x hr with e|e|e
    · exact e
    · exact (h (e ▸ hx)).elim
    · exact (h (e ▸ A.inv_mem hx)).elim
  by_cases z : Z ∈ A
  · refine ⟨1,by simp,le_antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · rcases q x hx.1 hx.2 with rfl|rfl <;> change _ ∈ members 1 <;> decide
    · refine ⟨?_,(le 1 6).mpr (by decide) hx⟩
      rcases (by decide : ∀ x ∈ members 1, x = 1 ∨ x = Z) x hx with rfl|rfl
      · exact A.one_mem
      · exact z
  · refine ⟨0,by simp,?_⟩
    rw [bottom,eq_bot_iff]
    exact fun x hx => mem_bot.mpr ((q x hx.1 hx.2).resolve_right (fun e => z (e ▸ hx.1)))

lemma byRotations (A : Subgroup D) : ∃ i, H i = A := by
  obtain ⟨i,hi,e⟩ := rotations A
  by_cases h : A ≤ H 6
  · exact ⟨i,e.symm.trans (inf_eq_left.mpr h)⟩
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
  have rule : ∀ i : I, (i = 0 ∨ i = 1 ∨ i = 6) → ∀ x : D, x ∉ members 6 →
      ∃ j : I, ∀ y : D, y ∈ members j ↔ y ∈ members i ∨ y*x⁻¹ ∈ members i := by decide
  obtain ⟨j,hj⟩ := rule i hi x hx'
  refine ⟨j,Subgroup.ext (fun y => ?_)⟩
  change y ∈ members j ↔ _
  rw [hj]
  change y ∈ H i ∨ y*x⁻¹ ∈ H i ↔ _
  rw [← e]
  constructor
  · rintro (h|h)
    · exact h.1
    · simpa using A.mul_mem h.1 hx
  · intro hy
    rcases (by decide : ∀ x : D, x ∉ members 6 → ∀ y : D,
      y ∈ members 6 ∨ y*x⁻¹ ∈ members 6) x hx' y with a|a
    · exact Or.inl ⟨hy,a⟩
    · exact Or.inr ⟨A.mul_mem hy (A.inv_mem hx),a⟩

lemma rotationNormal (i : I) :
    ((H i).Normal ↔ i ∈ normals) ∧
    ((H i).Normal ↔ H i ≤ H 6 ∨ Z ∈ H i) := by
  have test : (H i).Normal ↔ H i ≤ H 6 ∨ Z ∈ H i := by
    constructor
    · intro h
      exact (by decide : ∀ i : I, (∀ x ∈ members i, R*x*R⁻¹ ∈ members i) →
        members i ⊆ members 6 ∨ Z ∈ members i) i (fun x hx => h.conj_mem x hx R)
    · intro h
      exact ⟨(by decide : ∀ i : I, members i ⊆ members 6 ∨ Z ∈ members i →
        ∀ x ∈ members i, ∀ g : D, g*x*g⁻¹ ∈ members i) i h⟩
  exact ⟨test.trans ((by decide : ∀ i : I, members i ⊆ members 6 ∨ Z ∈ members i ↔ i ∈ normals) i),test⟩

def Claim : Prop :=
  Function.Bijective H ∧ Nat.card (Subgroup D) = 10 ∧
  H 0 = ⊥ ∧ H 9 = ⊤ ∧ (∀ i, Nat.card (H i) = sizes i) ∧
  (∀ i : I, 1 ≤ i → i ≤ 5 → ∀ x ∈ members i, x ≠ 1 → H i = zpowers x) ∧
  H 6 = zpowers R ∧ IsKleinFour (H 7) ∧ IsKleinFour (H 8) ∧
  (∀ i, (H i).Normal ↔ i ∈ normals) ∧ normals.card = 6 ∧
  (∀ i j, H i ⋖ H j ↔ (i,j) ∈ edges) ∧ edges.card = 15 ∧
  (∀ i, H 1 ≤ H i ↔ i ∈ ({1,6,7,8,9} : Finset I)) ∧
  IsKleinFour (D ⧸ H 1) ∧ Nonempty (Subgroup (D ⧸ H 1) ≃o Set.Ici (H 1))

lemma finish (sur : Function.Surjective H) (norm : ∀ i, (H i).Normal ↔ i ∈ normals) :
    Claim := by
  refine ⟨⟨inj,sur⟩,?_,bottom,top,size,pairs,C,K 7 (by simp),K 8 (by simp),norm,
    by decide,covers sur,by decide,?_,quotient,⟨QuotientGroup.comapMk'OrderIso _⟩⟩
  · rw [← Nat.card_congr (Equiv.ofBijective H ⟨inj,sur⟩),Nat.card_fin]
  · simp only [le]; decide

theorem listByOrder : Claim := finish byOrder normalByOrder

theorem specialiseTheDihedralList : Claim :=
  finish byRotations (fun i => (rotationNormal i).1)

end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Lattice
