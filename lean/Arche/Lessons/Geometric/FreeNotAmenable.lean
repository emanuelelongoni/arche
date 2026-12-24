import Mathlib

namespace Arche.Lessons.Geometric.FreeNotAmenable

open Finset
open scoped Classical
noncomputable section
variable {G H : Type*} [Group G] [Group H]

-- Count the sources of edges leaving F. Translation is injective.
def loss (F : Finset G) (k : G) : ℕ := (F.filter fun x => k*x ∉ F).card

def Amen (G : Type*) [Group G] := ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
  ∃ F : Finset G, F.Nonempty ∧ ∀ k ∈ K, (loss F k : ℝ) ≤ ε * F.card

lemma average {I : Type*} (K : Finset H) (ε : ℝ) (he : 0 < ε)
    (am : Amen G) (liftK : H → G)
    (pieces : ∀ F : Finset G, F.Nonempty → ∃ (J : Finset I) (P : I → Finset H),
      (∑ i ∈ J, (P i).card) = F.card ∧
      ∀ k ∈ K, ∑ i ∈ J, loss (P i) k ≤ loss F (liftK k)) :
    ∃ B : Finset H, B.Nonempty ∧ ∀ k ∈ K, (loss B k : ℝ) ≤ ε * B.card := by
  by_cases hk : K.Nonempty
  · have pos : (0 : ℝ) < K.card := by exact_mod_cast card_pos.mpr hk
    obtain ⟨F,hF,h⟩ := am (K.image liftK) _ (div_pos he pos)
    obtain ⟨J,P,size,bound⟩ := pieces F hF
    have total : ∑ i ∈ J, ∑ k ∈ K, (loss (P i) k : ℝ) ≤
        ∑ i ∈ J, ε * (P i).card := by
      rw [sum_comm, ← mul_sum, ← Nat.cast_sum, size]
      calc
        _ ≤ ∑ _k ∈ K, ε / K.card * F.card := by
          apply sum_le_sum
          intro k hK
          rw [← Nat.cast_sum]
          exact (Nat.cast_le.mpr (bound k hK)).trans (h _ (mem_image_of_mem _ hK))
        _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp
    obtain ⟨i,hi,hn⟩ : ∃ i ∈ J, (P i).Nonempty := by
      by_contra! h'
      have z := sum_eq_zero (s := J) (f := fun i => (P i).card)
        (fun i hi => card_eq_zero.mpr (h' i hi))
      exact (card_pos.mpr hF).ne (z.symm.trans size)
    by_contra! bad
    apply total.not_gt
    apply sum_lt_sum
    · intro j hj
      by_cases hj' : (P j).Nonempty
      · obtain ⟨k,hk',hlt⟩ := bad _ hj'
        exact hlt.le.trans (single_le_sum (f := fun k => (loss (P j) k : ℝ))
          (fun _ _ => by positivity) hk')
      · simp [not_nonempty_iff_eq_empty.mp hj',loss]
    · obtain ⟨k,hk',hlt⟩ := bad _ hn
      exact ⟨i,hi,hlt.trans_le (single_le_sum (f := fun k => (loss (P i) k : ℝ))
        (fun _ _ => by positivity) hk')⟩
  · exact ⟨{1},by simp,fun k h => (hk ⟨k,h⟩).elim⟩

-- Choose a representative of every right coset, and translate back.
lemma subgroup (am : Amen G) (f : H →* G) (hf : Function.Injective f) : Amen H := by
  let orbit := fun x : G => Set.range fun u : H => f u * x
  let pick := fun s : Set G => if h : s.Nonempty then h.choose else 1
  let r := fun x => pick (orbit x)
  have hr (x : G) : ∃ u, f u * r x = x := by
    have hrx : r x ∈ orbit x := by
      have hn : (orbit x).Nonempty := Set.range_nonempty _
      unfold r pick
      split
      · exact Exists.choose_spec _
      · contradiction
    obtain ⟨u,hu⟩ := hrx
    exact ⟨u⁻¹,by rw [← hu,map_inv,inv_mul_cancel_left]⟩
  choose p hp using hr
  have stable (k : H) (x : G) : r (f k*x) = r x := by
    apply congrArg pick
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u*k,by dsimp; rw [map_mul,mul_assoc]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u*k⁻¹,by dsimp; rw [map_mul,map_inv]; group⟩
  intro K ε he
  apply average (I := G) K ε he am f
  intro F _
  let D := fun i => F.filter fun x => r x = i
  let P := fun i => (D i).image p
  have back (i : G) {x} (hx : x ∈ D i) : f (p x)*i = x := by
    rw [← (mem_filter.mp hx).2,hp]
  refine ⟨F.image r,P,?_,?_⟩
  · conv => rhs; rw [card_eq_sum_card_fiberwise (f := r) (t := F.image r)
      (fun x hx => mem_image_of_mem _ hx)]
    apply sum_congr rfl
    intro i _
    apply card_image_iff.mpr
    intro x hx y hy e
    exact (back i hx).symm.trans ((congrArg (fun u => f u*i) e).trans (back i hy))
  · intro k _
    unfold loss
    conv => rhs; rw [card_eq_sum_card_fiberwise (f := r) (t := F.image r)
      (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)]
    apply sum_le_sum
    intro i _
    apply card_le_card_of_injOn (fun u => f u*i) _ (fun _ _ _ _ e => hf (mul_right_cancel e))
    intro u hu
    obtain ⟨hu,hout⟩ := mem_filter.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    dsimp only
    rw [back i hx]
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,fun h => hout ?_⟩,hi⟩
    apply mem_image.mpr
    refine ⟨f k*x,mem_filter.mpr ⟨h,(stable k x).trans hi⟩,hf ?_⟩
    apply mul_right_cancel (b := r x)
    rw [← stable k x,hp,stable,map_mul,mul_assoc,hp]

abbrev W := FreeGroup Bool
def letter (a b : Bool) : W := FreeGroup.mk [(a,b)]
def starts (a b : Bool) (x : W) := x.toWord.head? = some (a,b)

lemma grow (a b : Bool) (x : W) (h : ¬ starts a (!b) x) :
    starts a b (letter a b * x) ∧ x.toWord.length < (letter a b*x).toWord.length := by
  unfold starts letter at *
  simp [FreeGroup.toWord_mk_mul_eq,h]

def bin (F : Finset W) (D : W → Prop) (a b : Bool) :=
  (F.filter fun x => D x ∧ starts a b x).card

lemma four (F : Finset W) (D : W → Prop) :
    let c := bin F D
    c false false + c false true + c true false + c true true ≤ (F.filter D).card := by
  dsimp only [bin]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold starts
  cases h : x.toWord.head? with
  | none => simp
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> simp

lemma count (F : Finset W) (D : W → Prop) (a b : Bool)
    (hD : ∀ x ∈ F, ∀ y ∈ F, y.toWord.length < x.toWord.length → D x) :
    F.card ≤ loss F (letter a b) + bin F D a (!b) + bin F D a b := by
  let k := letter a b
  let L := F.filter fun x => k*x ∉ F
  let S := F.filter fun x => D x ∧ starts a (!b) x
  let T := F.filter fun x => D x ∧ starts a b x
  have rest : (F \ (L ∪ S)).card ≤ T.card := by
    apply card_le_card_of_injOn (k * ·) _ (mul_right_injective k).injOn
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hy : k*x ∈ F := by
      by_contra h
      exact hn (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    have no : ¬ starts a (!b) x := by
      intro h
      have lt : (k*x).toWord.length < x.toWord.length := by
        unfold starts at h
        unfold k letter
        simp only [FreeGroup.toWord_mk_mul_eq,h, ↓reduceIte]
        cases e : x.toWord <;> simp [e] at h ⊢
      exact hn (mem_union_right _ (mem_filter.mpr ⟨hx,hD x hx _ hy lt,h⟩))
    obtain ⟨hs,lt⟩ := grow a b x no
    exact mem_filter.mpr ⟨hy,hD _ hy x hx lt,hs⟩
  have := card_union_le L S
  have lower := le_card_sdiff (t := F) (s := L ∪ S)
  have hl : loss F (letter a b) = L.card := by
    unfold loss
    congr 1
    ext
    simp [L,k]
  rw [hl]
  change F.card ≤ L.card + S.card + T.card
  omega

/-- grp.geometric.free-not-amenable.proof-by-a-paradox. -/
theorem paradox (f : W →* G) (hf : Function.Injective f) : ¬ Amen G := by
  intro am
  obtain ⟨F,hF,h⟩ := subgroup am f hf {letter false false,letter true false}
    (1/4) (by norm_num)
  have pair (a : Bool) := count F (fun _ => True) a false (by simp)
  have all := four F (fun _ => True)
  have x := pair false
  have y := pair true
  simp at x y all
  have n : F.card ≤ loss F (letter false false) + loss F (letter true false) := by omega
  have p : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  linarith [show (F.card : ℝ) ≤ loss F (letter false false) + (loss F (letter true false) : ℝ)
    by exact_mod_cast n,h (letter false false) (by simp), h (letter true false) (by simp)]

-- Root each internal edge at its longer endpoint. A vertex has at most
-- one parent, and a shortest vertex of F has none in F.
lemma border (F : Finset W) (hF : F.Nonempty) :
    2*F.card+2 ≤ loss F (letter false false) + loss F (letter false true) +
      loss F (letter true false) + loss F (letter true true) := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image F (fun x => x.toWord.length) hF
  let D := fun x => x ≠ z
  have edge (a b : Bool) := count F D a b
  have hd : ∀ x ∈ F, ∀ y ∈ F, y.toWord.length < x.toWord.length → D x := by
    rintro x _ y hy h rfl
    exact h.not_ge (hmin y hy)
  have fewer (P : W → Prop) (hn : ¬ P z) : (F.filter P).card < F.card := card_lt_card
    ⟨filter_subset _ _,fun h => hn (mem_filter.mp (h hz)).2⟩
  have all := (four F D).trans_lt (fewer D (by simp [D]))
  have a := edge false false hd
  have b := edge false true hd
  have c := edge true false hd
  have d := edge true true hd
  simp only [Bool.not_true,Bool.not_false] at a b c d
  omega

/-- grp.geometric.free-not-amenable.proof-by-a-tree. -/
theorem tree (f : W →* G) (hf : Function.Injective f) : ¬ Amen G := by
  intro am
  obtain ⟨F,hF,h⟩ := subgroup am f hf {letter false false,letter false true,
    letter true false,letter true true} (1/4) (by norm_num)
  have e : 2*(F.card : ℝ)+2 ≤ (loss F (letter false false) : ℝ) +
      loss F (letter false true) + loss F (letter true false) + loss F (letter true true) :=
    by exact_mod_cast border F hF
  linarith [h (letter false false) (by simp),h (letter false true) (by simp),
    h (letter true false) (by simp),h (letter true true) (by simp)]

end
end Arche.Lessons.Geometric.FreeNotAmenable
