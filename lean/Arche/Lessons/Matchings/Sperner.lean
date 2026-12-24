import Mathlib

namespace Arche.Lessons.Matchings.Sperner
open Finset
open scoped Classical Nat
variable {n : ℕ}

def Anti (F : Finset (Finset (Fin n))) :=
  ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t

def Hit (s t : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :=
  ∀ x, x ∈ s ↔ p x ∈ t

lemma count (s t : Finset (Fin n)) (h : s.card = t.card) :
    (univ.filter (Hit s t)).card = s.card.factorial * (n - s.card).factorial := by
  let S : Set (Fin n) := ↑s
  let T : Set (Fin n) := ↑t
  have a : Fintype.card S = s.card := Fintype.card_coe _
  have b : Fintype.card T = t.card := Fintype.card_coe _
  let e := Fintype.equivOfCardEq (a.trans (h.trans b.symm))
  let d : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_compl_set,Fintype.card_compl_set,a,b,h])
  let D := Σ f : S ≃ T, {p : Equiv.Perm (Fin n) // ∀ x : S, p x = f x}
  let g : D → {p : Equiv.Perm (Fin n) // Hit s t p} := fun ⟨f,p⟩ =>
    ⟨p.val, by
      intro x
      constructor
      · intro i
        rw [show p.val x = f ⟨x,i⟩ from p.property ⟨x,i⟩]
        exact (f ⟨x,i⟩).property
      · intro j
        obtain ⟨y,hy⟩ := f.surjective ⟨_,j⟩
        have eq : p.val y = p.val x := (p.property y).trans (congrArg Subtype.val hy)
        exact p.val.injective eq ▸ y.property⟩
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨f,⟨p,hp⟩⟩ ⟨u,⟨q,hq⟩⟩ eq
      have pq : p = q := congrArg Subtype.val eq
      subst q
      have fu : f = u := Equiv.ext fun x => Subtype.ext ((hp x).symm.trans (hq x))
      subst u
      rfl
    · rintro ⟨p,hp⟩
      exact ⟨⟨Equiv.subtypeEquiv p (p := (· ∈ S)) (q := (· ∈ T)) hp,
        ⟨p,fun _ => rfl⟩⟩,rfl⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective g bij)]
  unfold D
  rw [Fintype.card_sigma]
  have aux (f : S ≃ T) :
      Fintype.card {p : Equiv.Perm (Fin n) // ∀ x : S, p x = f x} =
        (n - s.card).factorial := by
    rw [Fintype.card_congr (Equiv.Set.compl f),Fintype.card_equiv d,
      Fintype.card_compl_set,a,Fintype.card_fin]
  simp_rw [aux]
  rw [sum_const,card_univ,Fintype.card_equiv e,a,smul_eq_mul]

lemma doubleCount {α β : Type} (F : Finset α) (P : Finset β) (H : α → β → Prop)
    (k : ℕ) (bound : ∀ p ∈ P, (F.filter fun s => H s p).card ≤ k) :
    ∑ s ∈ F, (P.filter (H s)).card ≤ P.card * k := by
  have boole (s : Finset α) (p : α → Prop) : (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
  have boole2 (s : Finset β) (p : β → Prop) : (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
  simp only [boole] at bound
  simp only [boole2]
  rw [sum_comm]
  exact (sum_le_sum bound).trans_eq (by simp)

def first (n k : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val < k

lemma first_card {k : ℕ} (h : k ≤ n) : (first n k).card = k := by
  refine Eq.trans ?_ (card_range k)
  exact card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ e => Fin.ext e) (fun i hi =>
      ⟨⟨i,lt_of_lt_of_le (mem_range.mp hi) h⟩,mem_filter.mpr ⟨mem_univ _,mem_range.mp hi⟩,rfl⟩)

lemma chains (F : Finset (Finset (Fin n))) (h : Anti F) :
    ∑ s ∈ F, s.card.factorial * (n - s.card).factorial ≤ n.factorial := by
  let H := fun s : Finset (Fin n) => Hit (first n s.card) s
  have one (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :
      (F.filter fun s => H s p).card ≤ 1 := by
    apply card_le_one.mpr
    have aux : ∀ s ∈ F, ∀ t ∈ F, H s p → H t p → s.card ≤ t.card → s = t := by
      intro s hs t ht i j le
      apply h s hs t ht
      intro x hx
      obtain ⟨y,rfl⟩ := p.surjective x
      exact (j y).mp (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le
        (mem_filter.mp ((i y).mpr hx)).2 le⟩)
    intro s hs t ht
    obtain ⟨a,b⟩ := mem_filter.mp hs
    obtain ⟨c,d⟩ := mem_filter.mp ht
    exact (le_total s.card t.card).elim (aux s a t c b d) (fun l => (aux t c s a d b l).symm)
  have bd := doubleCount F univ H 1 one
  simp only [card_univ,Fintype.card_perm,Fintype.card_fin,mul_one] at bd
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bd
  intro s _
  have r := first_card (n := n) (k := s.card) (by simpa using card_le_univ s)
  exact (by rw [show H s = Hit (first n s.card) s from rfl,count _ _ r,r])

lemma middle (k n : ℕ) : n.choose k ≤ n.choose (n/2) := by
  rcases le_total k (n/2) with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
  · have low : n/2 ≤ k := h
    clear h
    induction k with
    | zero => rw [show n/2 = 0 by omega]
    | succ j ih =>
      by_cases hj : n/2 ≤ j
      swap
      · rw [show n/2 = j+1 by omega]
      specialize ih hj
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)

lemma sharp (n : ℕ) :
    Anti ((univ : Finset (Fin n)).powersetCard (n/2)) ∧
    ((univ : Finset (Fin n)).powersetCard (n/2)).card = n.choose (n/2) := by
  refine ⟨fun s hs t ht sub => eq_of_subset_of_card_le sub ?_,by simp⟩
  rw [(mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2]

/-- comb.order.sperner.proof-by-random-chains -/
theorem random (F : Finset (Finset (Fin n))) (h : Anti F) :
    F.card ≤ n.choose (n/2) ∧
    (Anti ((univ : Finset (Fin n)).powersetCard (n/2)) ∧
    ((univ : Finset (Fin n)).powersetCard (n/2)).card = n.choose (n/2)) := by
  have lym : ∑ s ∈ F, (n.choose s.card : ℚ)⁻¹ ≤ 1 := by
    have pos : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    apply le_of_mul_le_mul_right _ pos
    rw [sum_mul,one_mul]
    have eq (s : Finset (Fin n)) :
        (n.choose s.card : ℚ)⁻¹ * n.factorial =
          (s.card.factorial : ℚ) * (n - s.card).factorial := by
      have le : s.card ≤ n := by simpa using card_le_univ s
      rw [← div_eq_inv_mul,div_eq_iff (by exact_mod_cast (Nat.choose_pos le).ne'),mul_comm _ (n.choose s.card : ℚ),← mul_assoc]
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial le).symm
    simp_rw [eq]
    exact_mod_cast chains F h
  refine ⟨?_,sharp n⟩
  have bd : ∑ _s ∈ F, (n.choose (n/2) : ℚ)⁻¹ ≤ 1 := by
    refine le_trans (sum_le_sum fun s _ => ?_) lym
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le
      (by exact_mod_cast Nat.choose_pos (show s.card ≤ n by simpa using card_le_univ s))
      (by exact_mod_cast middle s.card n)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀
    (by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)),one_mul] at bd
  exact_mod_cast bd


abbrev Family (n : ℕ) := Finset (Finset (Fin n))
inductive Split (m : ℕ) : Family n → Prop
| chain (C : Family n) (k : ℕ)
    (bounds : ∀ s ∈ C, k ≤ s.card ∧ s.card + k ≤ m)
    (full : ∀ i, k ≤ i → i + k ≤ m → ∃ s ∈ C, s.card = i)
    (mono : ∀ s ∈ C, ∀ t ∈ C, s.card ≤ t.card → s ⊆ t) : Split m C
| join {C D} : Split m C → Split m D → Disjoint C D → Split m (C ∪ D)

lemma liftSplit {m : ℕ} {F : Family n} (e : Fin n) (h : Split m F)
    (fresh : ∀ s ∈ F, e ∉ s) : Split (m+1) (F ∪ F.image (insert e)) := by
  induction h with
  | @join C D _ _ dis ih jh =>
    rw [image_union,union_union_union_comm]
    refine Split.join (ih fun s i => fresh s (mem_union_left _ i))
      (jh fun s i => fresh s (mem_union_right _ i)) ?_
    apply disjoint_left.mpr
    intro s hs ht
    rcases mem_union.mp hs with i|i <;> rcases mem_union.mp ht with j|j
    · exact disjoint_left.mp dis i j
    · obtain ⟨t,_,rfl⟩ := mem_image.mp j
      exact fresh _ (mem_union_left _ i) (mem_insert_self _ _)
    · obtain ⟨t,_,rfl⟩ := mem_image.mp i
      exact fresh _ (mem_union_right _ j) (mem_insert_self _ _)
    · obtain ⟨t,hct,rfl⟩ := mem_image.mp i
      obtain ⟨u,hu,eq⟩ := mem_image.mp j
      have eq' := congrArg (fun z : Finset (Fin n) => z.erase e) eq
      simp [fresh _ (mem_union_right C hu),fresh _ (mem_union_left D hct)] at eq'
      exact disjoint_left.mp dis hct (eq' ▸ hu)
  | chain C k bounds full mono =>
    by_cases hn : C.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn,image_empty,union_empty]
      exact Split.chain ∅ (m+2) (by simp) (by intro i a b; omega) (by simp)
    obtain ⟨s,hs⟩ := hn
    have := bounds s hs
    obtain ⟨t,ht,top⟩ := full (m-k) (by omega) (by omega)
    have size : ∀ s ∈ C, (insert e s).card = s.card + 1 :=
      fun s i => card_insert_of_notMem (fresh s i)
    have eq : C ∪ C.image (insert e) =
        insert (insert e t) C ∪ (C.erase t).image (insert e) := by
      conv => lhs; rhs; arg 2; rw [← insert_erase ht]
      rw [image_insert,union_insert]
      simp
    rw [eq]
    apply Split.join
    · apply Split.chain _ k
      · intro u i
        rcases mem_insert.mp i with rfl|j
        · rw [size _ ht]; omega
        have := bounds u j
        omega
      · intro i a b
        by_cases c : i+k ≤ m
        · obtain ⟨u,j,r⟩ := full i a c
          exact ⟨u,mem_insert_of_mem j,r⟩
        exact ⟨_,mem_insert_self _ C,by rw [size _ ht]; omega⟩
      · intro u i v j le
        rcases mem_insert.mp i with rfl|i <;> rcases mem_insert.mp j with rfl|j
        · exact Subset.rfl
        · rw [size _ ht] at le
          have := bounds v j
          omega
        · have := bounds u i
          exact (mono u i t ht (by omega)).trans (subset_insert _ _)
        exact mono u i v j le
    · apply Split.chain _ (k+1)
      · intro u i
        obtain ⟨v,j,rfl⟩ := mem_image.mp i
        obtain ⟨ne,j⟩ := mem_erase.mp j
        have := bounds v j
        have lt : v.card < t.card := lt_of_not_ge fun l =>
          ne (eq_of_subset_of_card_le (mono v j t ht (by omega)) l)
        rw [size _ j]; omega
      · intro i a b
        obtain ⟨u,j,r⟩ := full (i-1) (by omega) (by omega)
        have ne : u ≠ t := by intro eq; subst u; omega
        exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨ne,j⟩),by rw [size _ j]; omega⟩
      · intro u i v j le
        obtain ⟨a,ha,rfl⟩ := mem_image.mp i
        obtain ⟨b,hb,rfl⟩ := mem_image.mp j
        have ia := (mem_erase.mp ha).2
        have ib := (mem_erase.mp hb).2
        rw [size _ ia,size _ ib] at le
        exact Finset.insert_subset_insert e (mono a ia b ib (by omega))
    · apply disjoint_left.mpr
      intro u i j
      obtain ⟨v,hv,rfl⟩ := mem_image.mp j
      rcases mem_insert.mp i with eq|i
      · have r := congrArg (fun z : Finset (Fin n) => z.erase e) eq
        simp [fresh t ht,fresh v (mem_erase.mp hv).2] at r
        exact (mem_erase.mp hv).1 r
      exact fresh _ i (mem_insert_self _ _)

lemma partition (U : Finset (Fin n)) : Split U.card U.powerset := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [card_empty,powerset_empty]
    apply Split.chain _ 0 <;> simp
  | @insert e U he ih =>
    rw [card_insert_of_notMem he,powerset_insert]
    exact liftSplit e ih (fun s i j => he (mem_powerset.mp i j))

/-- comb.order.sperner.proof-by-symmetric-chains -/
theorem symmetric (F : Family n) (h : Anti F) :
    F.card ≤ n.choose (n/2) ∧
    (Anti ((univ : Finset (Fin n)).powersetCard (n/2)) ∧
    ((univ : Finset (Fin n)).powersetCard (n/2)).card = n.choose (n/2)) := by
  let G := (univ : Finset (Fin n)).powersetCard (n/2)
  have bd (C : Family n) (hc : Split n C) : (C ∩ F).card ≤ (C ∩ G).card := by
    induction hc with
    | @join C D _ _ dis ih jh =>
      rw [union_inter_distrib_right,union_inter_distrib_right,
        card_union_of_disjoint (dis.mono (inter_subset_left) (inter_subset_left)),
        card_union_of_disjoint (dis.mono (inter_subset_left) (inter_subset_left))]
      exact Nat.add_le_add ih jh
    | chain C k bounds full mono =>
      by_cases hn : C.Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.mp hn]
      obtain ⟨s,i⟩ := hn
      have := bounds s i
      obtain ⟨t,j,r⟩ := full (n/2) (by omega) (by omega)
      refine le_trans (card_le_one.mpr ?_) (card_pos.mpr ⟨t,mem_inter.mpr
        ⟨j,mem_powersetCard.mpr ⟨subset_univ _,r⟩⟩⟩)
      intro a ha b hb
      obtain ⟨p,q⟩ := mem_inter.mp ha
      obtain ⟨u,v⟩ := mem_inter.mp hb
      exact (le_total a.card b.card).elim (fun l => h a q b v (mono a p b u l))
        (fun l => (h b v a q (mono b u a p l)).symm)
  have split := partition (univ : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at split
  have r := bd _ split
  rw [inter_eq_right.mpr (fun x _ => mem_powerset.mpr (subset_univ x)),
      inter_eq_right.mpr (fun x _ => mem_powerset.mpr (subset_univ x))] at r
  exact ⟨r.trans_eq (sharp n).2,sharp n⟩

end Arche.Lessons.Matchings.Sperner
