import Mathlib

namespace Arche.Lessons.Designs.Golay
open Finset
abbrev F := ZMod 2
abbrev W := Fin 8 → F

def wt (a : W) := ∑ i, (a i).val

def A : Fin 16 → W := ![
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 1, 0, 0, 0, 1],
  ![1, 0, 1, 0, 0, 0, 1, 1],
  ![0, 1, 0, 0, 0, 1, 1, 1],
  ![1, 0, 0, 0, 1, 1, 0, 1],
  ![0, 0, 0, 1, 1, 0, 1, 1],
  ![0, 0, 1, 1, 0, 1, 0, 1],
  ![0, 1, 1, 0, 1, 0, 0, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![0, 0, 1, 0, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0, 0],
  ![0, 1, 1, 1, 0, 0, 1, 0],
  ![1, 1, 1, 0, 0, 1, 0, 0],
  ![1, 1, 0, 0, 1, 0, 1, 0],
  ![1, 0, 0, 1, 0, 1, 1, 0]]

def addA : Fin 16 → Fin 16 → Fin 16 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  ![1, 0, 12, 15, 10, 14, 13, 11, 9, 8, 4, 7, 2, 6, 5, 3],
  ![2, 12, 0, 13, 9, 11, 15, 14, 10, 4, 8, 5, 1, 3, 7, 6],
  ![3, 15, 13, 0, 14, 10, 12, 9, 11, 7, 5, 8, 6, 2, 4, 1],
  ![4, 10, 9, 14, 0, 15, 11, 13, 12, 2, 1, 6, 8, 7, 3, 5],
  ![5, 14, 11, 10, 15, 0, 9, 12, 13, 6, 3, 2, 7, 8, 1, 4],
  ![6, 13, 15, 12, 11, 9, 0, 10, 14, 5, 7, 4, 3, 1, 8, 2],
  ![7, 11, 14, 9, 13, 12, 10, 0, 15, 3, 6, 1, 5, 4, 2, 8],
  ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
  ![9, 8, 4, 7, 2, 6, 5, 3, 1, 0, 12, 15, 10, 14, 13, 11],
  ![10, 4, 8, 5, 1, 3, 7, 6, 2, 12, 0, 13, 9, 11, 15, 14],
  ![11, 7, 5, 8, 6, 2, 4, 1, 3, 15, 13, 0, 14, 10, 12, 9],
  ![12, 2, 1, 6, 8, 7, 3, 5, 4, 10, 9, 14, 0, 15, 11, 13],
  ![13, 6, 3, 2, 7, 8, 1, 4, 5, 14, 11, 10, 15, 0, 9, 12],
  ![14, 5, 7, 4, 3, 1, 8, 2, 6, 13, 15, 12, 11, 9, 0, 10],
  ![15, 3, 6, 1, 5, 4, 2, 8, 7, 11, 14, 9, 13, 12, 10, 0]]

def B : Fin 16 → W := ![
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 1, 0, 1],
  ![0, 1, 0, 1, 1, 0, 0, 1],
  ![1, 0, 1, 1, 0, 0, 0, 1],
  ![0, 1, 1, 0, 0, 0, 1, 1],
  ![1, 1, 0, 0, 0, 1, 0, 1],
  ![1, 0, 0, 0, 1, 0, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 0, 1, 0, 0, 0],
  ![1, 1, 0, 1, 0, 0, 1, 0],
  ![1, 0, 1, 0, 0, 1, 1, 0],
  ![0, 1, 0, 0, 1, 1, 1, 0],
  ![1, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 0, 1, 0],
  ![0, 1, 1, 1, 0, 1, 0, 0]]

def addB : Fin 16 → Fin 16 → Fin 16 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  ![1, 0, 14, 12, 11, 15, 10, 13, 9, 8, 6, 4, 3, 7, 2, 5],
  ![2, 14, 0, 15, 13, 12, 9, 11, 10, 6, 8, 7, 5, 4, 1, 3],
  ![3, 12, 15, 0, 9, 14, 13, 10, 11, 4, 7, 8, 1, 6, 5, 2],
  ![4, 11, 13, 9, 0, 10, 15, 14, 12, 3, 5, 1, 8, 2, 7, 6],
  ![5, 15, 12, 14, 10, 0, 11, 9, 13, 7, 4, 6, 2, 8, 3, 1],
  ![6, 10, 9, 13, 15, 11, 0, 12, 14, 2, 1, 5, 7, 3, 8, 4],
  ![7, 13, 11, 10, 14, 9, 12, 0, 15, 5, 3, 2, 6, 1, 4, 8],
  ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
  ![9, 8, 6, 4, 3, 7, 2, 5, 1, 0, 14, 12, 11, 15, 10, 13],
  ![10, 6, 8, 7, 5, 4, 1, 3, 2, 14, 0, 15, 13, 12, 9, 11],
  ![11, 4, 7, 8, 1, 6, 5, 2, 3, 12, 15, 0, 9, 14, 13, 10],
  ![12, 3, 5, 1, 8, 2, 7, 6, 4, 11, 13, 9, 0, 10, 15, 14],
  ![13, 7, 4, 6, 2, 8, 3, 1, 5, 15, 12, 14, 10, 0, 11, 9],
  ![14, 2, 1, 5, 7, 3, 8, 4, 6, 10, 9, 13, 15, 11, 0, 12],
  ![15, 5, 3, 2, 6, 1, 4, 8, 7, 13, 11, 10, 14, 9, 12, 0]]

set_option maxHeartbeats 800000

lemma closedA : ∀ i j k, A (addA i j) k = A i k + A j k := by decide +kernel
lemma closedB : ∀ i j k, B (addB i j) k = B i k + B j k := by decide +kernel

lemma weightA : ∀ i, wt (A i) = 0 ∨ wt (A i) = 4 ∨ wt (A i) = 8 := by decide +kernel
lemma weightB : ∀ i, wt (B i) = 0 ∨ wt (B i) = 4 ∨ wt (B i) = 8 := by decide +kernel
lemma common : ∀ i j, (∀ k, A i k = B j k) → j = 0 ∨ j = 8 := by decide +kernel
lemma distinctA : ∀ i j, (∀ k, A i k = A j k) → i = j := by decide +kernel
lemma distinctB : ∀ i j, (∀ k, B i k = B j k) → i = j := by decide +kernel

lemma bit (c : F) : c = 0 ∨ c = 1 := (by decide : ∀ c : F, c = 0 ∨ c = 1) c

lemma cancel (a : W) : a+a = 0 := by
  funext i
  exact (by decide : ∀ c : F, c+c = 0) (a i)

abbrev I := Fin 3 × Fin 8
abbrev Word := I → F
abbrev Index := Fin 16 × Fin 16 × Fin 16

def encode (a b x : W) : Word := fun p => ![a+x,b+x,a+b+x] p.1 p.2
def code (i : Index) := encode (A i.1) (A i.2.1) (B i.2.2)

lemma addCode (i j : Index) :
    code (addA i.1 j.1,addA i.2.1 j.2.1,addB i.2.2 j.2.2) = code i + code j := by
  funext ⟨k,l⟩
  fin_cases k <;> simp [code,encode,closedA,closedB] <;> abel

def G : Submodule F Word where
  carrier := Set.range code
  zero_mem' := ⟨(0,0,0), by
    funext ⟨i,j⟩
    exact (by decide +kernel : ∀ i j, code (0,0,0) (i,j) = 0) i j⟩
  add_mem' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨_,addCode i j⟩
  smul_mem' := by
    rintro c _ ⟨i,rfl⟩
    rcases bit c with rfl|rfl
    · rw [zero_smul]
      exact ⟨(0,0,0),funext fun ⟨i,j⟩ =>
        (by decide +kernel : ∀ i j, code (0,0,0) (i,j) = 0) i j⟩
    · exact ⟨i, by simp⟩

lemma kernel (a b x : W) (h : encode a b x = 0) : a = 0 ∧ b = 0 ∧ x = 0 := by
  have l : a+x = 0 := funext fun i => congrFun h (0,i)
  have m : b+x = 0 := funext fun i => congrFun h (1,i)
  have r : a+b+x = 0 := funext fun i => congrFun h (2,i)
  have e := add_right_cancel (l.trans (cancel x).symm)
  have d := add_right_cancel (m.trans (cancel x).symm)
  rw [e,d,cancel,zero_add] at r
  exact ⟨e.trans r,d.trans r,r⟩

lemma injective : Function.Injective code := by
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ e
  have h := addCode (i,j,k) (l,m,n)
  rw [e] at h
  have z : code (l,m,n) + code (l,m,n) = 0 :=
    funext fun p => (by decide : ∀ c : F, c+c = 0) _
  obtain ⟨a,b,c⟩ := kernel _ _ _ (h.trans z)
  have eq (x y : W) (q : x+y = 0) := add_right_cancel (q.trans (cancel y).symm)
  change A (addA i l) = 0 at a
  change A (addA j m) = 0 at b
  change B (addB k n) = 0 at c
  rw [show A (addA i l) = A i + A l from funext (closedA i l)] at a
  rw [show A (addA j m) = A j + A m from funext (closedA j m)] at b
  rw [show B (addB k n) = B k + B n from funext (closedB k n)] at c
  rw [distinctA i l (congrFun (eq _ _ a)),distinctA j m (congrFun (eq _ _ b)),
    distinctB k n (congrFun (eq _ _ c))]

noncomputable def enumeration : Index ≃ G :=
  Equiv.ofInjective code injective

/-- comb.designs.golay.proof, dimension from the trivial kernel. -/
theorem dimension : Module.finrank F G = 12 := by
  classical
  have h := (Fintype.card_congr enumeration).trans (Module.card_eq_pow_finrank (K := F))
  simp [Index,F,ZMod.card] at h
  apply Nat.pow_right_injective (by decide : 1 < 2)
  exact h.symm.trans (by decide)

def weight (w : Word) := ∑ p, (w p).val

lemma parts (a b x : W) : weight (encode a b x) =
    wt (a+x) + wt (b+x) + wt (a+b+x) := by
  rw [weight,Fintype.sum_prod_type,Fin.sum_univ_three]
  rfl

-- The two overlaps with the repeated x cancel modulo four, coordinate by coordinate.
lemma overlap (a b x : W) :
    (wt (a+x) + wt (b+x) + wt (a+b+x)) % 4 =
      (wt a + wt b + wt (a+b) + 3 * wt x) % 4 := by
  have localEq : ∀ a b x : F, ((a+x).val+(b+x).val+(a+b+x).val : ℕ) % 4 =
      (a.val+b.val+(a+b).val+3*x.val) % 4 := by decide
  unfold wt
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  apply Nat.ModEq.sum
  intro i _
  exact localEq _ _ _

lemma parity (a x : W) : wt (a+x) % 2 = (wt a + wt x) % 2 := by
  unfold wt
  rw [← sum_add_distrib]
  apply Nat.ModEq.sum
  intro i _
  exact (by decide : ∀ a x : F, (a+x).val % 2 = (a.val+x.val) % 2) _ _

lemma emptyPart (w : W) (h : wt w = 0) : w = 0 := by
  funext i
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (w j).val)).mp h i (mem_univ i)
  exact (ZMod.val_eq_zero _).mp e

attribute [local irreducible] A B addA addB
lemma inA (i j) : ∃ k, A i + A j = A k :=
  ⟨addA i j,(funext (closedA i j)).symm⟩

/-- comb.designs.golay.proof, divisibility and exclusion of weight four. -/
theorem weights (w : Word) (hw : w ∈ G) : weight w % 4 = 0 ∧ weight w ≠ 4 := by
  obtain ⟨⟨i,j,k⟩,rfl⟩ := hw
  change weight (encode (A i) (A j) (B k)) % 4 = 0 ∧
    weight (encode (A i) (A j) (B k)) ≠ 4
  obtain ⟨l,hl⟩ := inA i j
  have d (r) : wt (A r) % 4 = 0 := by have := weightA r; omega
  have e : wt (B k) % 4 = 0 := by have := weightB k; omega
  rw [parts]
  constructor
  · rw [overlap,hl]
    have := d i
    have := d j
    have := d l
    omega
  rw [hl]
  intro four
  have even (r) : wt (A r+B k) % 2 = 0 := by rw [parity]; have := d r; omega
  have zero : wt (A i+B k) = 0 ∨ wt (A j+B k) = 0 ∨ wt (A l+B k) = 0 := by
    have := even i
    have := even j
    have := even l
    omega
  have shared (r) (z : wt (A r+B k) = 0) : k = 0 ∨ k = 8 :=
    common r k (congrFun (add_right_cancel ((emptyPart _ z).trans (cancel _).symm)))
  have key := zero.elim (shared i) (fun u => u.elim (shared j) (shared l))
  have same : B k = A k := by
    rcases key with rfl|rfl <;> funext t <;> revert t <;> decide +kernel
  have mult (r) : wt (A r+B k) % 4 = 0 := by
    obtain ⟨s,hs⟩ := inA r k
    rw [same,hs]
    exact d s
  have two : (A i+B k = 0 ∧ A j+B k = 0) ∨ (A i+B k = 0 ∧ A l+B k = 0) ∨
      (A j+B k = 0 ∧ A l+B k = 0) := by
    have := mult i
    have := mult j
    have := mult l
    have t : (wt (A i+B k) = 0 ∧ wt (A j+B k) = 0) ∨
        (wt (A i+B k) = 0 ∧ wt (A l+B k) = 0) ∨
        (wt (A j+B k) = 0 ∧ wt (A l+B k) = 0) := by omega
    rcases t with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
    · exact .inl ⟨emptyPart _ p,emptyPart _ q⟩
    · exact .inr (.inl ⟨emptyPart _ p,emptyPart _ q⟩)
    · exact .inr (.inr ⟨emptyPart _ p,emptyPart _ q⟩)
  have total : A i+B k + (A j+B k) + (A l+B k) = B k := by
    rw [← hl, add_add_add_comm (A i) (B k) (A j) (B k), cancel, add_zero, ← add_assoc, cancel, zero_add]
  have impossible : wt (B k) ≠ 4 := by rcases key with rfl|rfl <;> decide +kernel
  rcases two with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
    rw [p,q] at total four <;> simp only [zero_add,add_zero] at total <;>
    rw [total] at four <;> simp [wt] at four impossible <;> contradiction


open scoped symmDiff

def supp (w : Word) := univ.filter fun p => w p ≠ 0

lemma size (w : Word) : (supp w).card = weight w := by
  rw [supp,card_filter,weight]
  apply sum_congr rfl
  intro p _
  exact (by decide : ∀ a : F, (if a ≠ 0 then 1 else 0) = a.val) _

lemma distance (u v : G) (h : u ≠ v) : 8 ≤ (supp u.val ∆ supp v.val).card := by
  have eq : supp u.val ∆ supp v.val = supp (u.val+v.val) := by
    ext p
    simp only [mem_symmDiff,supp,mem_filter,mem_univ,true_and,Pi.add_apply,not_not]
    exact (by decide : ∀ a b : F, (a ≠ 0 ∧ b = 0 ∨ b ≠ 0 ∧ a = 0) ↔ a+b ≠ 0) _ _
  rw [eq,size]
  have z : weight (u.val+v.val) ≠ 0 := by
    intro hz
    apply h
    apply Subtype.ext
    funext p
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le ((u.val+v.val) j).val)).mp
      hz p (mem_univ p)
    exact (by decide : ∀ a b : F, (a+b).val = 0 → a=b) _ _ e
  have := weights _ (G.add_mem u.property v.property)
  omega

def errors (p : I) := (range 4).biUnion fun n => powersetCard n (univ.erase p)

lemma volume (p : I) : (errors p).card = 2048 := by
  unfold errors
  rw [card_biUnion]
  · simp only [card_powersetCard,card_erase_of_mem (mem_univ p),card_univ,
      I,Fintype.card_prod,Fintype.card_fin]
    decide
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b =>
      ne ((mem_powersetCard.mp a).2.symm.trans (mem_powersetCard.mp b).2)

lemma err (p : I) (s : Finset I) : s ∈ errors p ↔ p ∉ s ∧ s.card ≤ 3 := by
  simp only [errors,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · rintro ⟨i,h,sub,rfl⟩
    exact ⟨fun m => (mem_erase.mp (sub m)).1 rfl,by omega⟩
  · rintro ⟨h,m⟩
    exact ⟨_,by omega,fun i hi => mem_erase.mpr ⟨by grind,mem_univ i⟩,rfl⟩

lemma separate (p : I) (s : Finset I) (u v : G)
    (hu : ((supp u.val).erase p ∆ s).card ≤ 3)
    (hv : ((supp v.val).erase p ∆ s).card ≤ 3) : u = v := by
  by_contra ne
  have sub : supp u.val ∆ supp v.val ⊆ insert p
      (((supp u.val).erase p ∆ s) ∪ ((supp v.val).erase p ∆ s)) := by
    intro i
    simp only [mem_symmDiff,mem_insert,mem_union,mem_erase]
    grind
  have h := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le ((supp u.val).erase p ∆ s) ((supp v.val).erase p ∆ s)
  have := distance u v ne
  omega

/-- comb.designs.golay.proof, disjoint balls exhaust the punctured space. -/
theorem perfect (p : I) (s : Finset I) (hs : p ∉ s) :
    ∃! u : G, ((supp u.val).erase p ∆ s).card ≤ 3 := by
  classical
  let U := (univ.erase p).powerset
  let f : G × ↥(errors p) → ↥U := fun ⟨u,e⟩ =>
    ⟨(supp u.val).erase p ∆ e.val,mem_powerset.mpr (by
      have := ((err _ _).mp e.property).1
      intro i hi
      simp only [mem_symmDiff,mem_erase,mem_univ] at *
      grind)⟩
  have close (x : G × ↥(errors p)) :
      ((supp x.1.val).erase p ∆ (f x).val).card ≤ 3 := by
    simp only [f,symmDiff_symmDiff_cancel_left]
    exact ((err _ _).mp x.2.property).2
  have inj : Function.Injective f := by
    rintro ⟨u,e⟩ ⟨v,d⟩ eq
    have h := close (u,e)
    rw [eq] at h
    obtain rfl := separate p _ u v h (close (v,d))
    have q := congrArg (fun x : ↥U => (supp u.val).erase p ∆ x.val) eq
    simp only [f,symmDiff_symmDiff_cancel_left] at q
    rw [Subtype.ext q]
  have count : Fintype.card (G × ↥(errors p)) = Fintype.card ↥U := by
    rw [Fintype.card_prod,← Fintype.card_congr enumeration,Fintype.card_coe,
      Fintype.card_coe,volume,card_powerset,card_erase_of_mem (mem_univ p)]
    simp [Index,I]
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩
  obtain ⟨x,hx⟩ := onto.2 ⟨s,mem_powerset.mpr (by
    intro i hi
    exact mem_erase.mpr ⟨by grind,mem_univ i⟩)⟩
  have h := close x
  rw [hx] at h
  exact ⟨x.1,h,fun u hu => separate p s u x.1 hu h⟩


-- Indices 1 through 7 are the extended cyclic shifts, 8 is all ones.
def shifts (T : Fin 16 → W) := Submodule.span F
  (T '' {i | 1 ≤ i.val ∧ i.val ≤ 7})

lemma spanTable (T : Fin 16 → W) (op : Fin 16 → Fin 16 → Fin 16)
    (cl : ∀ i j k, T (op i j) k = T i k + T j k)
    (zero : T 0 = 0) (r : Fin 16) (hr : 1 ≤ r.val ∧ r.val ≤ 7) (one : op (op 1 2) r = 8)
    (comp : ∀ i, i.val > 8 → op 8 (i-8) = i) :
    (shifts T : Set W) = Set.range T := by
  have add (i j) : T (op i j) = T i + T j := funext (cl i j)
  let L : Submodule F W := {
    carrier := Set.range T
    zero_mem' := ⟨0,zero⟩
    add_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨_,add i j⟩
    smul_mem' := by
      rintro c _ ⟨i,rfl⟩
      rcases bit c with rfl|rfl
      · exact ⟨0,by simp [zero]⟩
      · exact ⟨i,by simp⟩ }
  have line (i : Fin 16) (h : 1 ≤ i.val ∧ i.val ≤ 7) : T i ∈ shifts T :=
    Submodule.subset_span ⟨i,h,rfl⟩
  apply Set.Subset.antisymm
  · change shifts T ≤ L
    exact Submodule.span_le.mpr (by rintro _ ⟨i,_,rfl⟩; exact ⟨i,rfl⟩)
  rintro _ ⟨i,rfl⟩
  change T i ∈ shifts T
  have all : T 8 ∈ shifts T := by
    rw [← one,add,add]
    exact (shifts T).add_mem ((shifts T).add_mem (line 1 (by decide)) (line 2 (by decide)))
      (line r hr)
  by_cases h : i.val > 8
  · have eq := (congrArg T (comp i h)).symm.trans (add _ _)
    rw [eq]
    exact (shifts T).add_mem all (line _ ((by decide : ∀ j : Fin 16, j.val > 8 →
      1 ≤ (j-8).val ∧ (j-8).val ≤ 7) i h))
  by_cases e : i = 8
  · exact e.symm ▸ all
  by_cases f : i = 0
  · rw [f,zero]; exact (shifts T).zero_mem
  exact line i (by omega)


open scoped Classical
/-- comb.designs.golay.proof, enumeration of both extended shift spans. -/
theorem small :
    (shifts A : Set W) = Set.range A ∧ (shifts B : Set W) = Set.range B ∧
    Fintype.card ↥(shifts A) = 16 ∧ Fintype.card ↥(shifts B) = 16 ∧
    (∀ w ∈ shifts A, wt w = 0 ∨ wt w = 4 ∨ wt w = 8) ∧
    (∀ w ∈ shifts B, wt w = 0 ∨ wt w = 4 ∨ wt w = 8) ∧
    ∀ w, w ∈ shifts A ∧ w ∈ shifts B ↔ w = 0 ∨ w = 1 := by
  have a := spanTable A addA closedA (by funext i; revert i; decide +kernel)
    4 (by decide) (by decide +kernel) (by decide +kernel)
  have b := spanTable B addB closedB (by funext i; revert i; decide +kernel)
    6 (by decide) (by decide +kernel) (by decide +kernel)
  have ea : Fin 16 ≃ ↥(shifts A) := (Equiv.ofInjective A (fun i j e =>
    distinctA i j (congrFun e))).trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp a.symm x))
  have eb : Fin 16 ≃ ↥(shifts B) := (Equiv.ofInjective B (fun i j e =>
    distinctB i j (congrFun e))).trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp b.symm x))
  refine ⟨a,b,(Fintype.card_congr ea.symm).trans (Fintype.card_fin _),
    (Fintype.card_congr eb.symm).trans (Fintype.card_fin _),?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,rfl⟩ := a.subset hw
    exact weightA i
  · intro w hw
    obtain ⟨i,rfl⟩ := b.subset hw
    exact weightB i
  intro w
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨i,rfl⟩ := a.subset ha
    obtain ⟨j,e⟩ := b.subset hb
    rw [← e]
    rcases common i j (congrFun e.symm) with rfl|rfl
    · left; funext t; revert t; decide +kernel
    · right; funext t; revert t; decide +kernel
  · rintro (rfl|rfl)
    · exact ⟨(shifts A).zero_mem,(shifts B).zero_mem⟩
    · exact ⟨a.symm.subset ⟨8,by funext t; revert t; decide +kernel⟩,
        b.symm.subset ⟨8,by funext t; revert t; decide +kernel⟩⟩


def shift (seed : Fin 7 → F) (i : Fin 16) (j : Fin 8) : F :=
  if j.val = 7 then 1 else seed ⟨(j.val+i.val-1)%7, Nat.mod_lt _ (by decide)⟩

lemma generators : ∀ i : Fin 16, 1 ≤ i.val ∧ i.val ≤ 7 → ∀ j,
    A i j = shift ![1,1,0,1,0,0,0] i j ∧
    B i j = shift ![0,0,0,1,0,1,1] i j := by decide +kernel

/-- comb.designs.golay.proof. Extended shifts, Turyn image and arbitrary puncture. -/
theorem certificate :
    (∀ i : Fin 16, 1 ≤ i.val ∧ i.val ≤ 7 → ∀ j,
      A i j = shift ![1,1,0,1,0,0,0] i j ∧ B i j = shift ![0,0,0,1,0,1,1] i j) ∧
    (shifts A : Set W) = Set.range A ∧ (shifts B : Set W) = Set.range B ∧
    Fintype.card ↥(shifts A) = 16 ∧ Fintype.card ↥(shifts B) = 16 ∧
    (∀ w ∈ shifts A, wt w = 0 ∨ wt w = 4 ∨ wt w = 8) ∧
    (∀ w ∈ shifts B, wt w = 0 ∨ wt w = 4 ∨ wt w = 8) ∧
    (∀ w, w ∈ shifts A ∧ w ∈ shifts B ↔ w = 0 ∨ w = 1) ∧
    Module.finrank F G = 12 ∧ (∀ w ∈ G, weight w % 4 = 0 ∧ weight w ≠ 4) ∧
    ∀ p : I, ∀ s : Finset I, p ∉ s → ∃! u : G, ((supp u.val).erase p ∆ s).card ≤ 3 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := small
  exact ⟨generators,a,b,c,d,e,f,g,dimension,weights,perfect⟩

end Arche.Lessons.Designs.Golay
