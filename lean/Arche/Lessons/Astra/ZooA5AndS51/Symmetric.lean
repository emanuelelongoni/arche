import Arche.Lessons.CertFour.PermSmall.Shared


namespace Arche.Lessons.Astra.ZooA5AndS51.Symmetric

open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall.Shared
set_option maxHeartbeats 3500000
abbrev S := Perm (Fin 5)
def row (m : Multiset ℕ) := Finset.univ.filter fun g : S => g.cycleType = m
lemma mem_row {g : S} {m} : g ∈ row m ↔ g.cycleType = m := by simp [row]

-- Choose supports and cyclic orders, starting each cycle at its minimum.
-- For pairs of pairs put the pair with the least entry first.
def choices0 : Finset S := {1}
lemma count0 : (row 0).card = 1 := by
  have he : row 0 = choices0 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices1 : Finset S := {swap 0 1,
  swap 0 2,
  swap 0 3,
  swap 0 4,
  swap 1 2,
  swap 1 3,
  swap 1 4,
  swap 2 3,
  swap 2 4,
  swap 3 4}
lemma count1 : (row {2}).card = 10 := by
  have he : row {2} = choices1 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices2 : Finset S := {swap 0 1 * swap 2 3,
  swap 0 1 * swap 2 4,
  swap 0 1 * swap 3 4,
  swap 0 2 * swap 1 3,
  swap 0 2 * swap 1 4,
  swap 0 2 * swap 3 4,
  swap 0 3 * swap 1 2,
  swap 0 3 * swap 1 4,
  swap 0 3 * swap 2 4,
  swap 0 4 * swap 1 2,
  swap 0 4 * swap 1 3,
  swap 0 4 * swap 2 3,
  swap 1 2 * swap 3 4,
  swap 1 3 * swap 2 4,
  swap 1 4 * swap 2 3}
lemma count2 : (row {2,2}).card = 15 := by
  have he : row {2,2} = choices2 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices3 : Finset S := {c[0,1,2],
  c[0,1,3],
  c[0,1,4],
  c[0,2,1],
  c[0,2,3],
  c[0,2,4],
  c[0,3,1],
  c[0,3,2],
  c[0,3,4],
  c[0,4,1],
  c[0,4,2],
  c[0,4,3],
  c[1,2,3],
  c[1,2,4],
  c[1,3,2],
  c[1,3,4],
  c[1,4,2],
  c[1,4,3],
  c[2,3,4],
  c[2,4,3]}
lemma count3 : (row {3}).card = 20 := by
  have he : row {3} = choices3 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices4 : Finset S := {c[0,1,2] * swap 3 4,
  c[0,1,3] * swap 2 4,
  c[0,1,4] * swap 2 3,
  c[0,2,1] * swap 3 4,
  c[0,2,3] * swap 1 4,
  c[0,2,4] * swap 1 3,
  c[0,3,1] * swap 2 4,
  c[0,3,2] * swap 1 4,
  c[0,3,4] * swap 1 2,
  c[0,4,1] * swap 2 3,
  c[0,4,2] * swap 1 3,
  c[0,4,3] * swap 1 2,
  c[1,2,3] * swap 0 4,
  c[1,2,4] * swap 0 3,
  c[1,3,2] * swap 0 4,
  c[1,3,4] * swap 0 2,
  c[1,4,2] * swap 0 3,
  c[1,4,3] * swap 0 2,
  c[2,3,4] * swap 0 1,
  c[2,4,3] * swap 0 1}
lemma count4 : (row {3,2}).card = 20 := by
  have he : row {3,2} = choices4 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices5 : Finset S := {c[0,1,2,3],
  c[0,1,2,4],
  c[0,1,3,2],
  c[0,1,3,4],
  c[0,1,4,2],
  c[0,1,4,3],
  c[0,2,1,3],
  c[0,2,1,4],
  c[0,2,3,1],
  c[0,2,3,4],
  c[0,2,4,1],
  c[0,2,4,3],
  c[0,3,1,2],
  c[0,3,1,4],
  c[0,3,2,1],
  c[0,3,2,4],
  c[0,3,4,1],
  c[0,3,4,2],
  c[0,4,1,2],
  c[0,4,1,3],
  c[0,4,2,1],
  c[0,4,2,3],
  c[0,4,3,1],
  c[0,4,3,2],
  c[1,2,3,4],
  c[1,2,4,3],
  c[1,3,2,4],
  c[1,3,4,2],
  c[1,4,2,3],
  c[1,4,3,2]}
lemma count5 : (row {4}).card = 30 := by
  have he : row {4} = choices5 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def choices6 : Finset S := {c[0,1,2,3,4],
  c[0,1,2,4,3],
  c[0,1,3,2,4],
  c[0,1,3,4,2],
  c[0,1,4,2,3],
  c[0,1,4,3,2],
  c[0,2,1,3,4],
  c[0,2,1,4,3],
  c[0,2,3,1,4],
  c[0,2,3,4,1],
  c[0,2,4,1,3],
  c[0,2,4,3,1],
  c[0,3,1,2,4],
  c[0,3,1,4,2],
  c[0,3,2,1,4],
  c[0,3,2,4,1],
  c[0,3,4,1,2],
  c[0,3,4,2,1],
  c[0,4,1,2,3],
  c[0,4,1,3,2],
  c[0,4,2,1,3],
  c[0,4,2,3,1],
  c[0,4,3,1,2],
  c[0,4,3,2,1]}
lemma count6 : (row {5}).card = 24 := by
  have he : row {5} = choices6 := by
    apply Finset.ext
    simp only [mem_row]
    decide +kernel
  rw [he]
  decide +kernel

def counts : Prop := (row 0).card = 1 ∧
  (row {2}).card = 10 ∧
  (row {2,2}).card = 15 ∧
  (row {3}).card = 20 ∧
  (row {3,2}).card = 20 ∧
  (row {4}).card = 30 ∧
  (row {5}).card = 24
def properties (x : S) : Prop :=
  (x.cycleType = 0 ∧ orderOf x = 1 ∧ sign x = 1) ∨
  (x.cycleType = {2} ∧ orderOf x = 2 ∧ sign x = -1) ∨
  (x.cycleType = {2,2} ∧ orderOf x = 2 ∧ sign x = 1) ∨
  (x.cycleType = {3} ∧ orderOf x = 3 ∧ sign x = 1) ∨
  (x.cycleType = {3,2} ∧ orderOf x = 6 ∧ sign x = -1) ∨
  (x.cycleType = {4} ∧ orderOf x = 4 ∧ sign x = -1) ∨
  (x.cycleType = {5} ∧ orderOf x = 5 ∧ sign x = 1)
lemma props (x : S) : properties x := by
  have key : ∀ t ∈ parts7.powerset, t.sum ≤ 5 → t = 0 ∨ t = {2} ∨ t = {2,2} ∨ t = {3} ∨ t = {3,2} ∨ t = {4} ∨ t = {5} := by decide +kernel
  have hs : x.cycleType.sum ≤ 5 := by simpa using sum_cycleType_le x
  have h := key _ (le_parts7 _ (hs.trans (by decide)) fun _ h => two_le_of_mem_cycleType h) hs
  unfold properties
  rw [sign_of_cycleType, ← lcm_cycleType]
  rcases h with h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

open Classical in
noncomputable def orders (k : ℕ) := Finset.univ.filter (fun x : S => orderOf x = k)

def distribution : Prop := (orders 1).card = 1 ∧
  (orders 2).card = 25 ∧
  (orders 3).card = 20 ∧
  (orders 4).card = 30 ∧
  (orders 5).card = 24 ∧
  (orders 6).card = 20
lemma totals : distribution := by
  have he : orders 1 = row 0 ∧ orders 2 = row {2} ∪ row {2,2} ∧
      orders 3 = row {3} ∧ orders 4 = row {4} ∧ orders 5 = row {5} ∧ orders 6 = row {3,2} := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext x <;> simp only [orders, Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_union,mem_row] <;>
      rcases props x with ⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩ <;> rw [e,h] <;> decide
  have hd : Disjoint (row {2}) (row {2,2}) := by
    rw [Finset.disjoint_left]
    intro x h h'
    exact (by decide : ({2} : Multiset ℕ) ≠ {2,2}) ((mem_row.mp h).symm.trans (mem_row.mp h'))
  obtain ⟨a,b,c,d,e,f⟩ := he
  unfold distribution
  rw [a,b,c,d,e,f,Finset.card_union_of_disjoint hd,count0,count1,count2,count3,count4,count5,count6]
  decide

abbrev t : S := swap 0 1
abbrev d : S := t * swap 2 3
abbrev r : S := c[0,1,2]
abbrev z : S := r * swap 3 4
abbrev q : S := c[0,1,2,3]
abbrev x : S := c[0,1,2,3,4]
lemma expo : Monoid.exponent S = 60 := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd.mpr
    intro g
    rcases props g with ⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩|⟨h,e,_⟩ <;> rw [e] <;> decide
  · have h := Nat.lcm_dvd (Monoid.order_dvd_exponent r)
      (Nat.lcm_dvd (Monoid.order_dvd_exponent q) (Monoid.order_dvd_exponent x))
    rw [← lcm_cycleType, ← lcm_cycleType, ← lcm_cycleType, show r.cycleType = {3} by decide +kernel,
      show q.cycleType = {4} by decide +kernel,show x.cycleType = {5} by decide +kernel] at h
    exact h


abbrev b : S := swap 2 3
abbrev w : S := swap 0 2 * swap 1 3
abbrev j : S := swap 3 4
abbrev C (a : S) := Subgroup.centralizer ({a} : Set S)

lemma checkList {a : S} {s : Finset S} {n : ℕ} (h : ∀ g : S, g * a * g⁻¹ = a ↔ g ∈ s)
    (hc : s.card = n) : Nat.card (C a) = n := by
  have he : (C a : Set S) = ↑s := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Finset.mem_coe, ← h, mul_inv_eq_iff_eq_mul]
    rfl
  change Nat.card ↥(C a : Set S) = _
  rw [he,Nat.card_coe_set_eq,Set.ncard_coe_finset,hc]

lemma size_t : Nat.card (C t) = 12 :=
  checkList (s := {1,t,swap 2 3,swap 2 4,swap 3 4,c[2,3,4],c[2,4,3],t * swap 2 3,t * swap 2 4,t * swap 3 4,t * c[2,3,4],t * c[2,4,3]}) (by decide +kernel) (by decide +kernel)

lemma size_d : Nat.card (C d) = 8 :=
  checkList (s := {1,t,b,t*b,w,t*w,b*w,t*b*w}) (by decide +kernel) (by decide +kernel)

lemma size_r : Nat.card (C r) = 6 :=
  checkList (s := {1,r,r*r,j,r*j,r*r*j}) (by decide +kernel) (by decide +kernel)

lemma size_z : Nat.card (C z) = 6 :=
  checkList (s := {1,z,z^2,z^3,z^4,z^5}) (by decide +kernel) (by decide +kernel)

lemma size_q : Nat.card (C q) = 4 :=
  checkList (s := {1,q,q^2,q^3}) (by decide +kernel) (by decide +kernel)

lemma size_x : Nat.card (C x) = 5 :=
  checkList (s := {1,x,x^2,x^3,x^4}) (by decide +kernel) (by decide +kernel)

lemma pair : ∀ g : S, g ∈ C t ↔ ∃ α β : S, (α = 1 ∨ α = t) ∧ β 0 = 0 ∧ β 1 = 1 ∧ g = α * β := by
  intro g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · have key : ∀ a : S, a*t = t*a → (a 0 = 0 ∧ a 1 = 1) ∨ ((t*a) 0 = 0 ∧ (t*a) 1 = 1) := by decide +kernel
    intro hg
    rcases key g hg with h|h
    · exact ⟨1,g,.inl rfl,h.1,h.2,(one_mul g).symm⟩
    · exact ⟨t,t*g,.inr rfl,h.1,h.2,by rw [← mul_assoc,show t*t = 1 by decide,one_mul]⟩
  · rintro ⟨a,y,ha,h0,h1,rfl⟩
    have hc : ∀ k : S, k 0 = 0 → k 1 = 1 → k*t = t*k := by decide +kernel
    have ht : Commute y t := hc _ h0 h1
    exact Commute.mul_left (by rcases ha with rfl|rfl; exact Commute.one_left _; exact Commute.refl _) ht

lemma generated_d : C d = Subgroup.closure ({t,b,w} : Set S) := by
  apply le_antisymm
  · intro g hg
    have key : ∀ a : S, a*d = d*a → a = 1 ∨ a = t ∨ a = b ∨ a = t*b ∨ a = w ∨ a = t*w ∨ a = b*w ∨ a = t*b*w := by decide +kernel
    let H := Subgroup.closure ({t,b,w} : Set S)
    have ht : t ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have hw : w ∈ H := Subgroup.subset_closure (by simp)
    change g ∈ H
    rcases key g (Subgroup.mem_centralizer_singleton_iff.mp hg) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals repeat' first | assumption | exact H.one_mem | apply H.mul_mem
  · rw [Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl <;>
      exact Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide +kernel)

lemma generated_r : C r = Subgroup.closure ({r,j} : Set S) := by
  apply le_antisymm
  · intro g hg
    have key : ∀ a : S, a*r = r*a → a = 1 ∨ a = r ∨ a = r*r ∨ a = j ∨ a = r*j ∨ a = r*r*j := by decide +kernel
    let H := Subgroup.closure ({r,j} : Set S)
    have hr : r ∈ H := Subgroup.subset_closure (by simp)
    have hj : j ∈ H := Subgroup.subset_closure (by simp)
    change g ∈ H
    rcases key g (Subgroup.mem_centralizer_singleton_iff.mp hg) with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals repeat' first | assumption | exact H.one_mem | apply H.mul_mem
  · rw [Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;>
      exact Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide +kernel)

lemma powers (a : S) (hx : Nat.card (C a) = orderOf a) : C a = Subgroup.zpowers a := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rw [Nat.card_zpowers,hx]

lemma center : Subgroup.center S = ⊥ := by
  refine eq_bot_iff.mpr fun a ha => ?_
  have h : row a.cycleType = {a} := by
    ext y
    rw [mem_row, eq_comm, ← isConj_iff_cycleType_eq,Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨u,rfl⟩ := isConj_iff.mp hy
      rw [Subgroup.mem_center_iff.mp ha u, mul_inv_cancel_right]
    · rintro rfl; exact IsConj.refl _
  have hh := congrArg Finset.card h
  rw [Finset.card_singleton] at hh
  rcases props a with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩
  · exact cycleType_eq_zero.mp h
  all_goals rw [h] at hh; simp only [count1,count2,count3,count4,count5,count6] at hh; omega

theorem certificate :
    counts ∧ (∀ a, properties a) ∧ (∀ a b : S, IsConj a b ↔ a.cycleType = b.cycleType) ∧
    Nat.card S = 120 ∧ 120 = 1+10+15+20+20+30+24 ∧ distribution ∧ Monoid.exponent S = 60 ∧
    t.cycleType = {2} ∧ d.cycleType = {2,2} ∧ r.cycleType = {3} ∧ z.cycleType = {3,2} ∧
    q.cycleType = {4} ∧ x.cycleType = {5} ∧
    Nat.card (C 1) = 120 ∧ Nat.card (C t) = 12 ∧ Nat.card (C d) = 8 ∧ Nat.card (C r) = 6 ∧ Nat.card (C z) = 6 ∧ Nat.card (C q) = 4 ∧ Nat.card (C x) = 5 ∧
    (∀ g : S, g ∈ C t ↔ ∃ α β : S, (α = 1 ∨ α = t) ∧ β 0 = 0 ∧ β 1 = 1 ∧ g = α * β) ∧
    C d = Subgroup.closure ({t,b,w} : Set S) ∧ C r = Subgroup.closure ({r,j} : Set S) ∧
    C z = Subgroup.zpowers z ∧ C q = Subgroup.zpowers q ∧ C x = Subgroup.zpowers x ∧
    Subgroup.center S = ⊥ := by
  have c : Nat.card S = 120 := by rw [Nat.card_perm,Nat.card_fin]; decide
  refine ⟨⟨count0,count1,count2,count3,count4,count5,count6⟩,props,fun _ _ => isConj_iff_cycleType_eq,
    c,rfl,totals,expo,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,size_t,size_d,size_r,size_z,size_q,size_x,pair,
    generated_d,generated_r,powers _ ?_,powers _ ?_,powers _ ?_,center⟩
  · rw [show C 1 = ⊤ by ext; simp [C,Subgroup.mem_centralizer_singleton_iff], Subgroup.card_top,c]
  · rw [size_z,← lcm_cycleType,show z.cycleType = {3,2} by decide +kernel]; decide
  · rw [size_q,← lcm_cycleType,show q.cycleType = {4} by decide +kernel]; decide
  · rw [size_x,← lcm_cycleType,show x.cycleType = {5} by decide +kernel]; decide

end Arche.Lessons.Astra.ZooA5AndS51.Symmetric
