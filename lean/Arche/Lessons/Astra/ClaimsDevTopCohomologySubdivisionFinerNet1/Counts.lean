import Arche.Lessons.SimplicialCohomology.TorusHomology
import Arche.Lessons.SimplicialCohomology.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Counts
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology
open TorusProducts TorusHomology Shared Subdivision Module
noncomputable section
open Classical
variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
abbrev Allowed (K : Complex V) := Simp K → Prop
abbrev Choices (q : Allowed K) := {s : Simp K // q s}
abbrev Flags (q : Allowed K) (n : ℕ) :=
  {t : Finset (Simp K) // t ∈ (bary K).faces ∧ t.card = n ∧ ∀ a ∈ t, q a}
def below (q : Allowed K) (s : Simp K) : Allowed K := fun a => q a ∧ a.val ⊂ s.val
def allOf (K : Complex V) : Allowed K := fun _ => True

def glue {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) : Flags q (n+1) := by
  obtain ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩ := z
  have hn : s ∉ t := fun h => (hq s h).2.2 (Finset.Subset.refl _)
  refine ⟨insert s t,?_, by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (hq b hb).2.1
    · rcases Finset.mem_insert.mp ha with h|h
      · left; rw [h]
      · exact Or.inl (hq a h).2.1
    · exact hf a ha b hb
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hs
    · exact (hq a ha).1

lemma largest {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) :
    large (glue z).val = z.1.val.val := by
  rcases z with ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩
  change large (insert s t) = s.val
  apply Finset.Subset.antisymm _ (le_large (Finset.mem_insert_self _ _))
  apply Finset.biUnion_subset.mpr
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Finset.Subset.refl _
  · exact (hq a ha).2.1

lemma recurrence (q : Allowed K) (n : ℕ) [Fintype (Choices q)] :
    Nat.card (Flags q (n+1)) =
    ∑ s : Choices q, Nat.card (Flags (below q s.val) n) := by
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_congr (Equiv.ofBijective (glue (q := q) (n := n)) _)
  constructor
  · rintro ⟨s,t⟩ ⟨a,b⟩ he
    have h := congrArg (fun w => large w.val) he
    rw [largest,largest] at h
    have sa : s = a := Subtype.ext (Subtype.ext h)
    subst a
    have h1 : insert s.val t.val = insert s.val b.val := congrArg Subtype.val he
    have nt : s.val ∉ t.val := fun h => (t.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have nb : s.val ∉ b.val := fun h => (b.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have tb : t = b := Subtype.ext (by
      simpa [Finset.erase_insert nt,Finset.erase_insert nb] using
        congrArg (fun w : Finset (Simp K) => w.erase s.val) h1)
    rw [tb]
  · rintro ⟨t,hf,hc,hq⟩
    obtain ⟨s,hs,he⟩ := large_mem hf (Finset.card_pos.mp (by omega))
    refine ⟨⟨⟨s,hq s hs⟩,⟨t.erase s,(bary K).down hf (Finset.erase_subset _ _),
      by rw [Finset.card_erase_of_mem hs,hc,Nat.add_sub_cancel],?_⟩⟩,
      Subtype.ext (Finset.insert_erase hs)⟩
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    have sub : a.val ⊆ s.val := he.symm ▸ le_large ha
    exact ⟨hq a ha,sub,fun h => ne (Subtype.ext (Finset.Subset.antisymm sub h))⟩

def cnt (q : Allowed K) (j : ℕ) := Nat.card {s : Choices q // s.val.val.card = j}
def Down (q : Allowed K) := ∀ s, q s → ∀ a : Simp K, a.val ⊆ s.val → q a

omit [LinearOrder V] in
lemma low_count (q : Allowed K) (dq : Down q) (s : Choices q) (j : ℕ) (hj : 0 < j) :
    cnt (below q s.val) j =
      if j < s.val.val.card then s.val.val.card.choose j else 0 := by
  unfold cnt
  split
  next h =>
    rw [← Finset.card_powersetCard,← Fintype.card_coe,← Nat.card_eq_fintype_card]
    let f := fun a : {a : Choices (below q s.val) // a.val.val.card = j} =>
      (⟨a.val.val.val,Finset.mem_powersetCard.mpr ⟨a.val.property.2.1,a.property⟩⟩ :
        ↥(s.val.val.powersetCard j))
    apply Nat.card_congr (Equiv.ofBijective f _)
    constructor
    · exact fun a b he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥(s.val.val.powersetCard j) => t.val) he)))
    · rintro ⟨t,ht⟩
      obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp ht
      let a : Simp K := ⟨t,K.down s.val.property.1 sub, Finset.card_pos.mp (hc.symm ▸ hj)⟩
      exact ⟨⟨⟨a,dq _ s.property a sub, sub,fun e =>
        (not_le_of_gt h) (hc ▸ Finset.card_le_card e)⟩,hc⟩,rfl⟩
  next h =>
    have : IsEmpty {a : Choices (below q s.val) // a.val.val.card = j} :=
      ⟨fun a => h (a.property ▸ Finset.card_lt_card a.val.property.2)⟩
    exact Nat.card_of_isEmpty

def Small (K : Complex V) := ∀ s : Simp K, s.val.card ≤ 3

omit [LinearOrder V] in
lemma sum_three (q : Allowed K) (sm : Small K) [Fintype (Choices q)] (f : Choices q → ℕ)
    (a b c : ℕ) (ha : ∀ i : Choices q, i.val.val.card = 1 → f i = a)
    (hb : ∀ i : Choices q, i.val.val.card = 2 → f i = b) (hc : ∀ i : Choices q, i.val.val.card = 3 → f i = c) :
    ∑ i, f i = cnt q 1 * a + cnt q 2 * b + cnt q 3 * c := by
  have eq (j k : ℕ) :
      cnt q j * k = ∑ i : Choices q, if i.val.val.card = j then k else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,cnt,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [eq,eq,eq,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have l := Finset.card_pos.mpr i.val.property.2
  have u := sm i.val
  have e : i.val.val.card = 1 ∨ i.val.val.card = 2 ∨ i.val.val.card = 3 := by omega
  rcases e with e|e|e <;> simp [e,ha i,hb i,hc i]

lemma one_flag (q : Allowed K) (sm : Small K) :
    Nat.card (Flags q 1) = cnt q 1 + cnt q 2 + cnt q 3 := by
  let := Fintype.ofFinite (Choices q)
  have zero (r : Allowed K) : Nat.card (Flags r 0) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨∅,(bary K).empty,rfl,by simp⟩,fun t => Subtype.ext (Finset.card_eq_zero.mp t.property.2.1)⟩
  rw [recurrence q 0]
  simp_rw [zero]
  simpa only [mul_one] using sum_three q sm (fun _ => 1) 1 1 1 (by simp) (by simp) (by simp)

lemma two_flag (q : Allowed K) (sm : Small K) (dq : Down q) :
    Nat.card (Flags q 2) = cnt q 2 * 2 + cnt q 3 * 6 := by
  let _ := Fintype.ofFinite (Choices q)
  rw [recurrence q 1, sum_three q sm _ 0 2 6]
  · simp
  all_goals
    intro i hi
    rw [one_flag _ sm, low_count q dq i 1 (by decide), low_count q dq i 2 (by decide),
      low_count q dq i 3 (by decide),hi]
    decide

lemma three_flag (q : Allowed K) (sm : Small K) (dq : Down q) :
    Nat.card (Flags q 3) = cnt q 3 * 6 := by
  let _ := Fintype.ofFinite (Choices q)
  have down (i : Choices q) : Down (below q i.val) :=
    fun s hs a ha => ⟨dq s hs.1 a ha,ha.trans hs.2.1,fun he => hs.2.2 (he.trans ha)⟩
  rw [recurrence q 2, sum_three q sm _ 0 0 6]
  · simp
  all_goals
    intro i hi
    rw [two_flag _ sm (down i), low_count q dq i 2 (by decide),
      low_count q dq i 3 (by decide),hi]
    decide

omit [LinearOrder V] in
lemma inheritSmall (sm : Small K) : Small (bary K) := by
  intro t
  have sub : t.val.image (fun s => s.val.card) ⊆ Finset.Icc 1 3 := by
    rintro _ hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr s.property.2,sm s⟩
  have inj : Set.InjOn (fun s : Simp K => s.val.card) t.val := by
    intro i hi j hj e
    rcases t.property.1 i hi j hj with h|h
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h (ge_of_eq e))
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h (le_of_eq e)).symm
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans (by decide)

omit [LinearOrder V] in
lemma all_cnt (j : ℕ) (hj : 0 < j) : cnt (allOf K) j = Nat.card (Face K j) :=
  Nat.card_congr
    { toFun := fun a => ⟨a.val.val.val,a.val.val.property.1,a.property⟩
      invFun := fun s => ⟨⟨⟨s.val,s.property.1,Finset.card_pos.mp (s.property.2.symm ▸ hj)⟩,trivial⟩,s.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [LinearOrder V] in
lemma all_flags (j : ℕ) : Nat.card (Face (bary K) j) = Nat.card (Flags (allOf K) j) :=
  Nat.card_congr
    { toFun := fun a => ⟨a.val,a.property.1,a.property.2,fun _ _ => trivial⟩
      invFun := fun s => ⟨s.val,s.property.1,s.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }


def Stats {W : Type} [Finite W] [DecidableEq W] (L : Complex W) (v e f z b : ℕ) :=
  Nat.card (Face L 1) = v ∧ Nat.card (Face L 2) = e ∧ Nat.card (Face L 3) = f ∧
  finrank ℤ ((chains ℤ L).Z 1) = z ∧ finrank ℤ ((chains ℤ L).B 1) = b

def Betti {W : Type} [Finite W] [DecidableEq W] (L : Complex W) :=
  finrank ℤ (H ℤ L false 1) = 1 ∧ finrank ℤ (H ℤ L false 2) = 2

lemma transfer (h : Betti K) : Betti (bary K) := by
  obtain ⟨_,iso⟩ := subdivision K
  exact ⟨(LinearEquiv.ofBijective _ (iso ℤ 0).1).finrank_eq.trans h.1,
    (LinearEquiv.ofBijective _ (iso ℤ 1).1).finrank_eq.trans h.2⟩

lemma nullity {R : Type} [CommRing R] [HasRankNullity.{0} R] [StrongRankCondition R] [IsNoetherianRing R] (D : Cx.{0} R) (n : ℕ) [Module.Finite R (D.X n)] :
    finrank R (D.H n) + finrank R (D.B n) = finrank R (D.Z n) := by
  have le : D.B n ≤ D.Z n := by
    cases n with
    | zero => exact le_top
    | succ i =>
      rintro _ ⟨x,rfl⟩
      exact D.sq i x
  rw [← (Submodule.comapSubtypeEquivOfLe le).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

lemma ranks (h : Betti K) :
    finrank ℤ ((chains ℤ K).Z 1) + Nat.card (Face K 1) = Nat.card (Face K 2) + 1 ∧
    finrank ℤ ((chains ℤ K).B 1) + 2 = finrank ℤ ((chains ℤ K).Z 1) := by
  let D := chains ℤ K
  let fin (n : ℕ) : Module.Finite ℤ (D.X n) := Module.Finite.of_basis (faceBasis ℤ K (n+1))
  have x := nullity D 0
  have y := nullity D 1
  have z : finrank ℤ (D.B 0) + finrank ℤ (D.Z 1) = finrank ℤ (D.X 1) :=
    (D.bd 0).finrank_range_add_finrank_ker
  have e (n : ℕ) : finrank ℤ (D.X n) = Nat.card (Face K (n+1)) :=
    finrank_eq_nat_card_basis (faceBasis ℤ K (n+1))
  dsimp only [D] at x y z e
  rw [← (bridge ℤ K 0).finrank_eq,h.1,Cx.Z,finrank_top] at x
  rw [← (bridge ℤ K 1).finrank_eq,h.2,add_comm] at y
  have xx := x.trans (e 0)
  have zz := z.trans (e 1)
  refine ⟨?_,y⟩
  rw [← xx,← zz]
  ac_rfl


def Tally {W : Type} [Finite W] [DecidableEq W] (L : Complex W) (v e f : ℕ) :=
  Small L ∧ Betti L ∧ Nat.card (Face L 1) = v ∧ Nat.card (Face L 2) = e ∧ Nat.card (Face L 3) = f

lemma stats {v e f : ℕ} (h : Tally K v e f) : Stats K v e f (e+1-v) (e+1-v-2) := by
  obtain ⟨_,hb,a,b,c⟩ := h
  obtain ⟨z,y⟩ := ranks hb
  exact ⟨a,b,c,by omega,by omega⟩

lemma nextTally {v e f : ℕ} (h : Tally K v e f) :
    Tally (bary K) (v+e+f) (e*2+f*6) (f*6) := by
  obtain ⟨sm,hb,a,b,c⟩ := h
  have dq : Down (allOf K) := fun _ _ _ _ => trivial
  refine ⟨inheritSmall sm, transfer hb, ?_, ?_, ?_⟩
  · rw [all_flags,one_flag _ sm,all_cnt 1 (by decide),all_cnt 2 (by decide),all_cnt 3 (by decide),a,b,c]
  · rw [all_flags,two_flag _ sm dq,all_cnt 2 (by decide),all_cnt 3 (by decide),b,c]
  · rw [all_flags,three_flag _ sm dq,all_cnt 3 (by decide),c]

lemma start : Tally torus 7 21 14 := by
  refine ⟨fun s => torus_small s.property.1,⟨?_,?_⟩,?_,?_,?_⟩
  · exact ((bridge ℤ torus 0).trans torus_groups.zero.some).finrank_eq.trans (by simp)
  · exact ((bridge ℤ torus 1).trans torus_groups.one.some).finrank_eq.trans
      (by simp [finrank_prod])
  · rw [← finrank_eq_nat_card_basis (faceBasis ℤ torus 1)]
    exact (finrank_eq_nat_card_basis points.choose).trans (by simp)
  · rw [← finrank_eq_nat_card_basis (faceBasis ℤ torus 2)]
    exact (finrank_eq_nat_card_basis edges.choose).trans (by simp)
  · rw [← finrank_eq_nat_card_basis (faceBasis ℤ torus 3)]
    exact (finrank_eq_nat_card_basis (triangles ℤ).choose).trans (by simp)

lemma statsAny {W : Type} [Finite W] [DecidableEq W] (L : Complex W) {v e f : ℕ}
    (h : Tally L v e f) : Stats L v e f (e+1-v) (e+1-v-2) := by
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder W, o.toDecidableEq = ‹DecidableEq W› := by
    obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin W
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  exact stats h

lemma finish {W : Type} [Finite W] [DecidableEq W] (L : Complex W) (h : Tally L 42 126 84) :
    Stats L 42 126 84 85 83 ∧ Stats (bary L) 252 756 504 505 503 := by
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder W, o.toDecidableEq = ‹DecidableEq W› := by
    obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin W
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  have hs := nextTally h
  exact ⟨stats h,statsAny _ hs⟩

theorem certificate :
    Stats torus 7 21 14 15 13 ∧
    Stats (bary torus) 42 126 84 85 83 ∧
    Stats (bary (bary torus)) 252 756 504 505 503 :=
  ⟨stats start,finish _ (nextTally start)⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Counts
