import Arche.Lessons.CertFour.PermSmall.NormalS4

noncomputable section
namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Cycles
open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.CertFour.PermSmall.NormalS4

abbrev S := Perm (Fin 4)
abbrev t : S := swap 0 1
abbrev r : S := c[0,1,2]
abbrev q : S := c[0,1,2,3]

def row (m : Multiset ℕ) : Finset S := Finset.univ.filter fun g => g.cycleType = m
lemma mem_row {g : S} {m} : g ∈ row m ↔ g.cycleType = m := by simp [row]

def counts : Prop :=
  (row 0).card = 1 ∧ (row {2}).card = 6 ∧ (row {2,2}).card = 3 ∧
  (row {3}).card = 8 ∧ (row {4}).card = 6

def classes : Prop := counts ∧ ∀ g h : S, IsConj g h ↔ g.cycleType = h.cycleType

-- The choices are the two moved points, the partner of point 3,
-- a fixed point and orientation, and an ordering of the three points after 0.
def transpositions : Finset S := {t, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 2 3}
def doubles : Finset S := {d3, d2, d1}
def triples : Finset S := {c[1,2,3],c[1,3,2],c[0,2,3],c[0,3,2],
  c[0,1,3],c[0,3,1],r,c[0,2,1]}
def fours : Finset S := {q,c[0,1,3,2],c[0,2,1,3],c[0,2,3,1],c[0,3,1,2],c[0,3,2,1]}

set_option maxHeartbeats 1500000 in
theorem choices : row 0 = {1} ∧ row {2} = transpositions ∧ row {2,2} = doubles ∧
    row {3} = triples ∧ row {4} = fours := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Finset.ext <;> simp only [mem_row] <;> decide +kernel

theorem choosing : classes := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := choices
  refine ⟨?_,fun _ _ => isConj_iff_cycleType_eq⟩
  unfold counts
  rw [h0,h1,h2,h3,h4]
  decide +kernel

abbrev C (x : S) := Subgroup.centralizer ({x} : Set S)

def small : Finset S := {1,t,swap 2 3,d1}
def large : Finset S := {1,t,swap 2 3,d1,d2,d3,c[0,2,1,3],c[0,3,1,2]}

def centralizers : Prop :=
  (C t : Set S) = ↑small ∧ (C d1 : Set S) = ↑large ∧
  C r = Subgroup.zpowers r ∧ C q = Subgroup.zpowers q ∧
  Nat.card (C 1) = 24 ∧ Nat.card (C t) = 4 ∧ Nat.card (C d1) = 8 ∧
  Nat.card (C r) = 3 ∧ Nat.card (C q) = 4

lemma central_count {x : S} {s : Finset S} (h : ∀ g : S, g * x * g⁻¹ = x ↔ g ∈ s) :
    (C x : Set S) = ↑s ∧ Nat.card (C x) = s.card := by
  have he : (C x : Set S) = ↑s := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Finset.mem_coe, ← h, mul_inv_eq_iff_eq_mul]
    rfl
  exact ⟨he, by change Nat.card ↥(C x : Set S) = _; rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset]⟩

theorem central : centralizers := by
  obtain ⟨e1,h1⟩ := central_count (x := t) (s := small) (by decide +kernel)
  obtain ⟨e2,h2⟩ := central_count (x := d1) (s := large) (by decide +kernel)
  obtain ⟨_,h3⟩ := central_count (x := r) (s := {1,r,r^2}) (by decide +kernel)
  obtain ⟨_,h4⟩ := central_count (x := q) (s := {1,q,q^2,q^3}) (by decide +kernel)
  rw [show ({1,r,r^2} : Finset S).card = 3 by decide +kernel] at h3
  rw [show ({1,q,q^2,q^3} : Finset S).card = 4 by decide +kernel] at h4
  have powers (x : S) (hx : Nat.card (C x) = orderOf x) : C x = Subgroup.zpowers x := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    rw [Nat.card_zpowers,hx]
  refine ⟨e1,e2,powers _ ?_, powers _ ?_, ?_,h1.trans (by decide +kernel),
    h2.trans (by decide +kernel),h3,h4⟩
  · rw [h3,← lcm_cycleType,show r.cycleType = {3} by decide +kernel]; rfl
  · rw [h4,← lcm_cycleType,show q.cycleType = {4} by decide +kernel]; rfl
  · rw [show C 1 = ⊤ by ext; simp [C,Subgroup.mem_centralizer_singleton_iff],
      Subgroup.card_top,card_S4]


lemma included {x : S} {m : Multiset ℕ} (ht : x.cycleType = m) : conjugatesOf x ⊆ ↑(row m) := by
  intro y hy
  obtain ⟨a,rfl⟩ := isConj_iff.mp (show IsConj x y from hy)
  exact mem_row.mpr (cycleType_conj.trans ht)

lemma orbitSize (x : S) : (conjugatesOf x).ncard * Nat.card (C x) = 24 := by
  rw [← Subgroup.index_centralizer_eq_ncard]
  exact (C x).index_mul_card.trans card_S4

private lemma lower {x : S} {m : Multiset ℕ} (ht : x.cycleType = m) :
    (conjugatesOf x).ncard ≤ (row m).card := by
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (included ht)

private lemma oneClass {x : S} {m : Multiset ℕ} (ht : x.cycleType = m)
    (hc : (row m).card ≤ (conjugatesOf x).ncard) {y z : S}
    (hy : y.cycleType = m) (hz : z.cycleType = m) : IsConj y z := by
  have he := Set.eq_of_subset_of_ncard_le (included ht) (by rwa [Set.ncard_coe_finset])
  have hy' : y ∈ conjugatesOf x := he.symm ▸ (show y ∈ (↑(row m) : Set S) from mem_row.mpr hy)
  have hz' : z ∈ conjugatesOf x := he.symm ▸ (show z ∈ (↑(row m) : Set S) from mem_row.mpr hz)
  exact (show IsConj x y from hy').symm.trans hz'

-- Here only conjugation invariance and the five centralizers are used.
theorem byCentralizers : classes := by
  obtain ⟨_,_,_,_,h0,h1,h2,h3,h4⟩ := central
  have a0 := orbitSize 1
  have a1 := orbitSize t
  have a2 := orbitSize d1
  have a3 := orbitSize r
  have a4 := orbitSize q
  rw [h0] at a0
  rw [h1] at a1
  rw [h2] at a2
  rw [h3] at a3
  rw [h4] at a4
  have t0 : (1 : S).cycleType = 0 := by simp
  have t1 : t.cycleType = {2} := by decide +kernel
  have t2 : d1.cycleType = {2,2} := by decide +kernel
  have t3 : r.cycleType = {3} := by decide +kernel
  have t4 : q.cycleType = {4} := by decide +kernel
  have l0 := lower t0
  have l1 := lower t1
  have l2 := lower t2
  have l3 := lower t3
  have l4 := lower t4
  let T : Finset (Multiset ℕ) := {0,{2},{2,2},{3},{4}}
  let U := Finset.univ.filter fun x : S => x.cycleType ∈ T
  have total : U.card = ∑ m ∈ T, (row m).card := by
    refine (Finset.card_eq_sum_card_fiberwise (s := U) (t := T) (f := cycleType)
      (fun x hx => (Finset.mem_filter.mp hx).2)).trans (Finset.sum_congr rfl ?_)
    intro m hm
    apply congrArg Finset.card
    ext x; simp [U,mem_row]; exact fun h => h.symm ▸ hm
  unfold T at total
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at total
  have cap := Finset.card_le_univ U
  rw [← Nat.card_eq_fintype_card,card_S4] at cap
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact cycleType_conj.symm
  · intro h
    have hu : U = Finset.univ := Finset.eq_univ_of_card U
      (by rw [← Nat.card_eq_fintype_card,card_S4]; omega)
    have hx : x.cycleType ∈ T := (Finset.mem_filter.mp
      (show x ∈ U from hu.symm ▸ Finset.mem_univ _)).2
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx|hx|hx|hx|hx
    · exact oneClass t0 (by omega) hx (h.symm.trans hx)
    · exact oneClass t1 (by omega) hx (h.symm.trans hx)
    · exact oneClass t2 (by omega) hx (h.symm.trans hx)
    · exact oneClass t3 (by omega) hx (h.symm.trans hx)
    · exact oneClass t4 (by omega) hx (h.symm.trans hx)

def properties (x : S) : Prop :=
  (x.cycleType = 0 ∧ orderOf x = 1 ∧ sign x = 1) ∨
  (x.cycleType = {2} ∧ orderOf x = 2 ∧ sign x = -1) ∨
  (x.cycleType = {2,2} ∧ orderOf x = 2 ∧ sign x = 1) ∨
  (x.cycleType = {3} ∧ orderOf x = 3 ∧ sign x = 1) ∨
  (x.cycleType = {4} ∧ orderOf x = 4 ∧ sign x = -1)

lemma props (x : S) : properties x := by
  unfold properties
  rw [sign_of_cycleType, ← lcm_cycleType]
  have h := types x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> rw [h] <;> decide +kernel

open Classical in
def orders (k : ℕ) := Finset.univ.filter (fun x : S => orderOf x = k)

lemma distributions :
    (orders 1).card = 1 ∧ (orders 2).card = 9 ∧ (orders 3).card = 8 ∧ (orders 4).card = 6 := by
  have he : orders 1 = row 0 ∧ orders 2 = row {2} ∪ row {2,2} ∧
      orders 3 = row {3} ∧ orders 4 = row {4} := by
    refine ⟨?_,?_,?_,?_⟩ <;> ext x <;> simp only [orders, Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_union,mem_row] <;>
      rcases props x with ⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩ <;> rw [e,h] <;> decide
  obtain ⟨a,b,c,d,e⟩ := choosing.1
  have hd : Disjoint (row {2}) (row {2,2}) := by
    rw [Finset.disjoint_left]
    intro x h h'
    exact (by decide : ({2} : Multiset ℕ) ≠ {2,2}) ((mem_row.mp h).symm.trans (mem_row.mp h'))
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2,Finset.card_union_of_disjoint hd,a,b,c,d,e]
  decide

lemma expo : Monoid.exponent S = 12 := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd.mpr
    intro x
    rcases props x with ⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e] <;> decide
  · have h := Nat.lcm_dvd (Monoid.order_dvd_exponent r) (Monoid.order_dvd_exponent q)
    rw [← lcm_cycleType, ← lcm_cycleType,show r.cycleType = {3} by decide +kernel,
      show q.cycleType = {4} by decide +kernel] at h
    exact h

lemma center : Subgroup.center S = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have h : row x.cycleType = {x} := by
    ext y
    rw [mem_row, eq_comm, ← choosing.2,Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := isConj_iff.mp hy
      rw [Subgroup.mem_center_iff.mp hx z, mul_inv_cancel_right]
    · rintro rfl; exact IsConj.refl _
  have hh := congrArg Finset.card h
  rw [Finset.card_singleton] at hh
  obtain ⟨_,b,c,d,e⟩ := choosing.1
  rcases props x with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
  · exact cycleType_eq_zero.mp h
  all_goals rw [h] at hh; omega

theorem byChoices :
    (row 0 = {1} ∧ row {2} = transpositions ∧ row {2,2} = doubles ∧
      row {3} = triples ∧ row {4} = fours) ∧ classes ∧ (∀ x, properties x) ∧
    ((orders 1).card = 1 ∧ (orders 2).card = 9 ∧ (orders 3).card = 8 ∧ (orders 4).card = 6) ∧
    Monoid.exponent S = 12 ∧ centralizers ∧ Subgroup.center S = ⊥ :=
  ⟨choices,choosing,props,distributions,expo,central,center⟩

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Cycles
