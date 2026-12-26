import Mathlib
namespace Arche.Lessons.Astra.AbelianGenerators1.Climb

open Subgroup
variable {G : Type*} [CommGroup G]

/-- Adjoining g multiplies the cardinality by the order of its coset,
and that same order bounds the exponent needed to descend a step. -/
theorem step (H K : Subgroup G) (g : G) (hg : IsOfFinOrder g)
    (h : H ≤ K) (hk : g ∈ K) (gen : ∀ M : Subgroup G, H ≤ M → g ∈ M → K ≤ M) :
    ∃ t : ℕ, t ∣ orderOf g ∧ Nat.card K = Nat.card H * t ∧
      ∀ x ∈ K, ∃ r : ℕ, r < t ∧ x / g ^ r ∈ H := by
  classical
  let L := H.subgroupOf K
  let q := QuotientGroup.mk' L
  let u : K := ⟨g,hk⟩
  let c := q u
  let M := (zpowers c).comap q
  have covers : K ≤ M.map K.subtype := by
    apply gen
    · intro a ha
      refine ⟨⟨a,h ha⟩, ?_, rfl⟩
      change q ⟨a,h ha⟩ ∈ zpowers c
      have eq : q ⟨a,h ha⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr ha
      rw [eq]
      exact one_mem _
    · exact ⟨u,mem_zpowers c,rfl⟩
  have cyc : ∀ y, y ∈ zpowers c := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L y
    obtain ⟨a,ha,ea⟩ := covers x.property
    have e : a = x := Subtype.ext ea
    subst a
    exact ha
  have divides : orderOf c ∣ orderOf g := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have eq : u ^ orderOf g = 1 := Subtype.ext (pow_orderOf_eq_one g)
    change q u ^ orderOf g = 1
    rw [← map_pow,eq,map_one]
  refine ⟨orderOf c,divides,?_,?_⟩
  · have cardL : Nat.card L = Nat.card H :=
      Nat.card_congr (subgroupOfEquivOfLe h).toEquiv
    rw [card_eq_card_quotient_mul_card_subgroup L, cardL,
      orderOf_eq_card_of_forall_mem_zpowers cyc, mul_comm]
  · have hc : IsOfFinOrder c :=
      orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos divides hg.orderOf_pos)
    intro x hx
    let a : K := ⟨x,hx⟩
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp
      (hc.mem_zpowers_iff_mem_range_orderOf.mp (cyc (q a)))
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    change a / u ^ r ∈ L
    apply (QuotientGroup.eq_one_iff _).mp
    change q (a / u ^ r) = 1
    rw [map_div,map_pow,div_eq_one]
    exact er.symm

theorem chain {n : ℕ} (g : Fin n → G) (hg : ∀ i, IsOfFinOrder (g i)) :
    Finite (closure (Set.range g)) ∧
    Nat.card (closure (Set.range g)) ∣ ∏ i, orderOf (g i) ∧
    ∀ x ∈ closure (Set.range g), ∃ r : Fin n → ℕ,
      (∀ i, r i < orderOf (g i)) ∧ x = ∏ i, g i ^ r i := by
  induction n with
  | zero =>
    have e : closure (Set.range g) = ⊥ := by simp
    rw [e]
    refine ⟨inferInstance, by simp, ?_⟩
    intro x hx
    refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_⟩
    simpa using mem_bot.mp hx
  | succ n ih =>
    let f : Fin n → G := fun i => g i.castSucc
    let H := closure (Set.range f)
    let K := closure (Set.range g)
    have h : H ≤ K := (closure_le _).mpr (by
      rintro _ ⟨i,rfl⟩
      exact subset_closure ⟨i.castSucc,rfl⟩)
    have hk : g (Fin.last n) ∈ K := subset_closure ⟨_,rfl⟩
    have gen : ∀ M : Subgroup G, H ≤ M → g (Fin.last n) ∈ M → K ≤ M := by
      intro M hM hm
      apply (closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      induction i using Fin.lastCases with
      | last => exact hm
      | cast j => exact hM (subset_closure ⟨j,rfl⟩)
    obtain ⟨hfin,hd,hn⟩ := ih f (fun i => hg i.castSucc)
    obtain ⟨t,ht,eq,reduce⟩ := step H K _ (hg _) h hk gen
    have hp := (hg (Fin.last n)).orderOf_pos
    refine ⟨?_,?_,?_⟩
    · apply Nat.finite_of_card_ne_zero
      change Nat.card K ≠ 0
      rw [eq]
      exact mul_ne_zero (Nat.card_pos (α := H)).ne' (Nat.pos_of_dvd_of_pos ht hp).ne'
    · rw [Fin.prod_univ_castSucc,eq]
      exact Nat.mul_dvd_mul hd ht
    · intro x hx
      obtain ⟨s,hs,hx'⟩ := reduce x hx
      obtain ⟨r,hr,er⟩ := hn _ hx'
      refine ⟨Fin.snoc (α := fun _ => ℕ) r s, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hs.trans_le (Nat.le_of_dvd hp ht)
        | cast j => rw [Fin.snoc_castSucc]; exact hr j
      · rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (div_eq_iff_eq_mul.mp er)

theorem certificate {n : ℕ} (g : Fin n → G) (hg : ∀ i, IsOfFinOrder (g i))
    (gen : closure (Set.range g) = ⊤) :
    (∀ x : G, ∃ r : Fin n → ℕ, (∀ i, r i < orderOf (g i)) ∧ x = ∏ i, g i ^ r i) ∧
    Finite G ∧ Nat.card G ∣ ∏ i, orderOf (g i) ∧ Nat.card G ≤ ∏ i, orderOf (g i) := by
  obtain ⟨_,hd,hn⟩ := chain g hg
  rw [gen,card_top] at hd
  rw [gen] at hn
  have hp : 0 < ∏ i, orderOf (g i) := Finset.prod_pos fun i _ => (hg i).orderOf_pos
  exact ⟨fun x => hn x (mem_top x), Nat.finite_of_card_ne_zero
    (Nat.pos_of_dvd_of_pos hd hp).ne', hd, Nat.le_of_dvd hp hd⟩

end Arche.Lessons.Astra.AbelianGenerators1.Climb
