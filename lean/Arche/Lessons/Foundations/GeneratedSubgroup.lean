import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.GeneratedSubgroup

open Subgroup

variable {G : Type*} [Group G]

private abbrev Letter (S : Set G) := S × Bool
private abbrev Word (S : Set G) := List (Letter S)

private def letterValue {S : Set G} (l : Letter S) : G :=
  if l.2 then l.1.val⁻¹ else l.1.val

private def wordValue {S : Set G} (w : Word S) : G :=
  (w.map letterValue).prod

private def flip {S : Set G} (l : Letter S) : Letter S := (l.1, !l.2)

private theorem flipValue {S : Set G} (l : Letter S) :
    letterValue (flip l) = (letterValue l)⁻¹ := by
  obtain ⟨x, b⟩ := l
  cases b <;> simp [flip, letterValue]

private theorem wordAppend {S : Set G} (u v : Word S) : wordValue (u ++ v) = wordValue u * wordValue v := by
  simp only [wordValue, List.map_append, List.prod_append]

private theorem wordInverse {S : Set G} (w : Word S) :
    wordValue (w.reverse.map flip) = (wordValue w)⁻¹ := by
  induction w with
  | nil => simp [wordValue]
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, wordAppend, ih]
    simp only [List.map_cons, List.map_nil, wordValue, List.prod_cons, List.prod_nil, mul_one]
    rw [flipValue, mul_inv_rev]

-- grp.foundations.generated-subgroup.proof-words-form-the-smallest-subgroup
private def wordSubgroup (S : Set G) : Subgroup G where
  carrier := Set.range (wordValue (S := S))
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u ++ v, wordAppend u v⟩
  inv_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u.reverse.map flip, wordInverse u⟩

private theorem containedInWords {S : Set G} : S ⊆ wordSubgroup S := by
  intro x hx
  exact ⟨[(⟨x, hx⟩, false)], by simp [wordValue, letterValue]⟩

private theorem wordsLieIn {S : Set G} (H : Subgroup G) (h : S ⊆ H) (w : Word S) :
    wordValue w ∈ H := by
  induction w using List.reverseRecOn with
  | nil => exact H.one_mem
  | append_singleton w l ih =>
    rw [wordAppend]
    apply H.mul_mem ih
    obtain ⟨x, b⟩ := l
    cases b
    · simpa [wordValue, letterValue] using h x.property
    · simpa [wordValue, letterValue] using H.inv_mem (h x.property)

theorem closureIsWords (S : Set G) : (closure S : Set G) = Set.range (wordValue (S := S)) := by
  ext x
  constructor
  · intro hx
    exact (closure_le (wordSubgroup S)).mpr containedInWords hx
  · rintro ⟨w, rfl⟩
    exact wordsLieIn (closure S) subset_closure w

private theorem repeatedLetter {S : Set G} (l : Letter S) (n : ℕ) :
    wordValue (List.replicate n l) = letterValue l ^ n := by
  simp [wordValue]

private theorem wordOfIntegerPower {S : Set G} (s : S) (n : ℤ) :
    ∃ w : Word S, wordValue w = s.val ^ n := by
  cases n with
  | ofNat n =>
    refine ⟨List.replicate n (s, false), ?_⟩
    change wordValue (List.replicate n (s, false)) = s.val ^ (n : ℤ)
    rw [repeatedLetter, zpow_natCast]
    rfl
  | negSucc n =>
    refine ⟨List.replicate (n + 1) (s, true), ?_⟩
    rw [repeatedLetter, show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
    exact inv_pow _ _

private def powerProduct {S : Set G} (powers : List (S × ℤ)) : G :=
  (powers.map fun p => p.1.val ^ p.2).prod

theorem closureIsPowerProducts (S : Set G) :
    (closure S : Set G) = Set.range (powerProduct (S := S)) := by
  rw [closureIsWords]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.map (fun p => (p.1, if p.2 then (-1 : ℤ) else 1)), ?_⟩
    unfold powerProduct wordValue
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨s, b⟩ _
    cases b <;> simp [letterValue]
  · rintro ⟨powers, rfl⟩
    induction powers with
    | nil => exact ⟨[], rfl⟩
    | cons p ps ih =>
      obtain ⟨u, hu⟩ := wordOfIntegerPower p.1 p.2
      obtain ⟨v, hv⟩ := ih
      exact ⟨u ++ v, by rw [wordAppend, hu, hv]; rfl⟩

-- grp.foundations.check-on-generators.proof-minimality
theorem closureMinimal (S : Set G) (H : Subgroup G) (h : S ⊆ H) : closure S ≤ H :=
  (closure_le H).mpr h

private def commutingWith (x : G) : Subgroup G where
  carrier := {g | Commute g x}
  one_mem' := Commute.one_left x
  mul_mem' := fun hg hh => hg.mul_left hh
  inv_mem' := fun h => h.inv_left

theorem commuteWithClosureByMinimality (S : Set G) (x : G)
    (h : ∀ s ∈ S, Commute s x) (y : G) (hy : y ∈ closure S) : Commute y x :=
  closureMinimal S (commutingWith x) (fun s hs => h s hs) hy

-- grp.foundations.check-on-generators.proof-induct-on-words
theorem commuteWithClosureByWords (S : Set G) (x : G)
    (h : ∀ s ∈ S, Commute s x) (y : G) (hy : y ∈ closure S) : Commute y x := by
  have hw : y ∈ Set.range (wordValue (S := S)) := closureIsWords S ▸ hy
  clear hy
  obtain ⟨w, rfl⟩ := hw
  induction w using List.reverseRecOn with
  | nil => exact Commute.one_left x
  | append_singleton w l ih =>
    rw [wordAppend]
    apply ih.mul_left
    obtain ⟨s, b⟩ := l
    cases b
    · simpa [wordValue, letterValue] using h s s.property
    · simpa [wordValue, letterValue] using (h s s.property).inv_left

-- grp.foundations.generated-by-commuting.proof-sort-the-word (adjacent exchanges)
theorem commuteOfTwoWordsBySwapping (S : Set G) (h : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (u v : Word S) : Commute (wordValue u) (wordValue v) := by
  have letters (p q : Letter S) : Commute (letterValue p) (letterValue q) := by
    obtain ⟨s, b⟩ := p
    obtain ⟨t, c⟩ := q
    have hc := h s.val s.property t.val t.property
    cases b <;> cases c
    · exact hc
    · exact hc.inv_right
    · exact hc.inv_left
    · exact hc.inv_left.inv_right
  have hc : ((u ++ v).map letterValue).Pairwise Commute := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall letters
  have perm := (List.perm_append_comm (l₁ := u) (l₂ := v)).map (letterValue (S := S))
  have eq := perm.prod_eq' hc
  change wordValue u * wordValue v = wordValue v * wordValue u
  change wordValue (u ++ v) = wordValue (v ++ u) at eq
  simpa only [wordAppend] using eq

-- grp.foundations.generated-by-commuting.proof-centralise-twice
theorem closuresCommuteByMinimality (S T : Set G) (h : ∀ s ∈ S, ∀ t ∈ T, Commute s t)
    (x y : G) (hx : x ∈ closure S) (hy : y ∈ closure T) : Commute x y := by
  have step (t : G) (ht : t ∈ T) : Commute t x :=
    (commuteWithClosureByMinimality S t (fun s hs => h s hs t ht) x hx).symm
  exact (commuteWithClosureByMinimality T x step y hy).symm

-- grp.foundations.join-is-products-from-the-union.proof-inverses-stay-in-the-union
theorem joinIsProducts {I : Type*} (H : I → Subgroup G) :
    ((⨆ i, H i : Subgroup G) : Set G) =
      {x : G | ∃ l : List G, (∀ a ∈ l, ∃ i, a ∈ H i) ∧ l.prod = x} := by
  let U := ⋃ i, (H i : Set G)
  have he : closure U = ⨆ i, H i := (iSup_eq_closure H).symm
  rw [← he, closureIsWords]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.map letterValue, ?_, rfl⟩
    intro a ha
    obtain ⟨⟨u, b⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp u.property
    cases b
    · exact ⟨i, hi⟩
    · exact ⟨i, (H i).inv_mem hi⟩
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨w, hw⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have ha : a ∈ U := Set.mem_iUnion.mpr (hl a List.mem_cons_self)
      refine ⟨(⟨a, ha⟩, false) :: w, ?_⟩
      change a * wordValue w = a * l.prod
      rw [hw]

-- grp.foundations.finite-subset-generates.proof-collect-the-letters
theorem finitePartOfGeneratingSet (X : Set G) (hx : closure X = ⊤)
    (generators : Finset G) (hg : closure (generators : Set G) = ⊤) :
    ∃ F : Finset G, (F : Set G) ⊆ X ∧ closure (F : Set G) = ⊤ := by
  classical
  have someWord (g : G) : ∃ w : Word X, wordValue w = g := by
    have h : g ∈ closure X := by rw [hx]; exact mem_top _
    change g ∈ (closure X : Set G) at h
    rw [closureIsWords] at h
    exact h
  choose w hw using someWord
  let elements (g : G) := ((w g).map fun a => a.1.val).toFinset
  let F := generators.biUnion elements
  have sub : (F : Set G) ⊆ X := by
    intro x h
    obtain ⟨g, _, hx'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
    exact l.1.property
  have generatorsLieIn : (generators : Set G) ⊆ closure (F : Set G) := by
    intro g hg
    have letters (l : Letter X) (hl : l ∈ w g) : l.1.val ∈ closure (F : Set G) :=
      subset_closure (Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩)
    have wordIn (v : Word X) (h : ∀ l ∈ v, l.1.val ∈ closure (F : Set G)) :
        wordValue v ∈ closure (F : Set G) := by
      induction v with
      | nil => exact (closure (F : Set G)).one_mem
      | cons l v ih =>
        have h1 := h l List.mem_cons_self
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        change letterValue l * wordValue v ∈ closure (F : Set G)
        apply (closure (F : Set G)).mul_mem _ h2
        obtain ⟨x, b⟩ := l
        cases b
        · exact h1
        · exact (closure (F : Set G)).inv_mem h1
    rw [← hw g]
    exact wordIn _ letters
  refine ⟨F, sub, le_antisymm le_top ?_⟩
  rw [← hg]
  exact closureMinimal _ _ generatorsLieIn

theorem irredundantFinitePart (X : Set G) (hx : closure X = ⊤)
    (generators : Finset G) (hg : closure (generators : Set G) = ⊤) :
    ∃ F : Finset G, (F : Set G) ⊆ X ∧ closure (F : Set G) = ⊤ ∧
      ∀ P : Finset G, P ⊂ F → closure (P : Set G) ≠ ⊤ := by
  classical
  obtain ⟨F, hF, hf⟩ := finitePartOfGeneratingSet X hx generators hg
  let prop (n : ℕ) := ∃ T : Finset G, T ⊆ F ∧ closure (T : Set G) = ⊤ ∧ T.card = n
  have existsCard : ∃ n, prop n := ⟨F.card, F, Finset.Subset.rfl, hf, rfl⟩
  obtain ⟨T, ht, htgen, htc⟩ := Nat.find_spec existsCard
  refine ⟨T, fun x hx => hF (ht hx), htgen, ?_⟩
  intro P hp hpg
  have smaller := Finset.card_lt_card hp
  have min := Nat.find_min' existsCard (m := P.card) ⟨P, hp.subset.trans ht, hpg, rfl⟩
  omega

section Collecting

private theorem productCons {S : Set G} (p : S × ℤ) (ps : List (S × ℤ)) :
    powerProduct (p :: ps) = p.1.val ^ p.2 * powerProduct ps := rfl

-- Move the leading factor past each block with a different base.
-- At an equal base, combine the two exponents without changing the order of the other blocks.
private theorem insertBlock {S : Set G} (p : S × ℤ) (ps : List (S × ℤ))
    (distinct : (ps.map Prod.fst).Nodup)
    (commute : ∀ q ∈ ps, Commute (p.1.val ^ p.2) (q.1.val ^ q.2)) :
    ∃ qs : List (S × ℤ),
      (qs.map Prod.fst).Nodup ∧ (∀ s ∈ qs.map Prod.fst, s = p.1 ∨ s ∈ ps.map Prod.fst) ∧
        powerProduct qs = p.1.val ^ p.2 * powerProduct ps := by
  classical
  induction ps with
  | nil => exact ⟨[p], by simp, by simp, rfl⟩
  | cons q ps ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    by_cases same : q.1 = p.1
    · refine ⟨(p.1, p.2 + q.2) :: ps, ?_, ?_, ?_⟩
      · simpa only [List.map_cons, List.nodup_cons, ← same] using distinct
      · intro s hs
        rcases List.mem_cons.mp hs with eq | tail
        · exact Or.inl eq
        · exact Or.inr (List.mem_cons_of_mem _ tail)
      · rw [productCons, productCons, ← mul_assoc, same, zpow_add]
    · have htail := ih distinct.2 (fun r hr => commute r (List.mem_cons_of_mem _ hr))
      obtain ⟨qs, hd, hc, hp⟩ := htail
      refine ⟨q :: qs, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun h => (hc q.1 h).elim same distinct.1, hd⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inr List.mem_cons_self
        · exact (hc s hs).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      · rw [productCons, productCons, hp, ← mul_assoc, ← mul_assoc,
          (commute q List.mem_cons_self).eq]

private theorem collectBlocks {S : Set G} (commute : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (ps : List (S × ℤ)) :
    ∃ qs : List (S × ℤ), (qs.map Prod.fst).Nodup ∧ powerProduct qs = powerProduct ps := by
  induction ps with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p ps ih =>
    obtain ⟨qs, hq, hv⟩ := ih
    obtain ⟨rs, hr, _, he⟩ := insertBlock p qs hq
      (fun q _ => (commute p.1.val p.1.property q.1.val q.1.property).zpow_zpow _ _)
    exact ⟨rs, hr, by rw [he, hv, productCons]⟩

theorem distinctPowerBlocksBySwapping (S : Set G) (commute : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (x : G) (hx : x ∈ closure S) :
    ∃ qs : List (S × ℤ), (qs.map Prod.fst).Nodup ∧ powerProduct qs = x := by
  change x ∈ (closure S : Set G) at hx
  rw [closureIsPowerProducts] at hx
  obtain ⟨ps, rfl⟩ := hx
  exact collectBlocks commute ps

private theorem blockInverse {S : Set G} (ps : List (S × ℤ)) :
    powerProduct (ps.reverse.map fun p => (p.1, -p.2)) = (powerProduct ps)⁻¹ := by
  induction ps with
  | nil => simp [powerProduct]
  | cons p ps ih =>
    simp only [List.reverse_cons, List.map_append]
    change (((ps.reverse.map fun p => (p.1, -p.2)) ++ [(p.1, -p.2)]).map
        (fun p : S × ℤ => p.1.val ^ p.2)).prod = _
    rw [List.map_append, List.prod_append]
    change powerProduct (ps.reverse.map fun p => (p.1, -p.2)) *
      (p.1.val ^ (-p.2) * 1) = _
    rw [ih, mul_one, zpow_neg, productCons, mul_inv_rev]

-- grp.foundations.generated-by-commuting.proof-centralise-twice, part 2
theorem distinctPowerBlocksBySubgroup (S : Set G) (h : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    (closure S : Set G) = {x | ∃ qs : List (S × ℤ), (qs.map Prod.fst).Nodup ∧ powerProduct qs = x} := by
  let P : Subgroup G :=
    { carrier := {x | ∃ qs : List (S × ℤ), (qs.map Prod.fst).Nodup ∧ powerProduct qs = x}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u, _, rfl⟩ ⟨v, _, rfl⟩
        have h₁ (x : S) : x.val ∈ closure S := subset_closure x.property
        have pair (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) : Commute x y :=
          closuresCommuteByMinimality S S h x y (h₁ ⟨x, hx⟩) (h₁ ⟨y, hy⟩)
        obtain ⟨w, hw, he⟩ := collectBlocks pair (u ++ v)
        exact ⟨w, hw, by rw [he]; simp only [powerProduct, List.map_append, List.prod_append]⟩
      inv_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨u.reverse.map fun p => (p.1, -p.2), ?_, blockInverse u⟩
        simpa only [List.map_map, List.map_reverse, List.nodup_reverse, Function.comp_def] using hu }
  have contains : S ⊆ P := by
    intro s hs
    exact ⟨[(⟨s, hs⟩, 1)], by simp, by simp [powerProduct]⟩
  ext x
  constructor
  · intro hx
    exact closureMinimal S P contains hx
  · intro hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [closureIsPowerProducts]
    exact ⟨w, rfl⟩

end Collecting

section Rationals

private def divideInteger (N : ℚ) : ℤ →+ ℚ where
  toFun k := k / N
  map_zero' := by simp
  map_add' x y := by simp [add_div]

-- grp.foundations.q-not-finitely-generated.proof-common-denominator
theorem finiteRationalSubgroupIsCyclic (F : Finset ℚ) :
    ∃ c : ℚ, AddSubgroup.closure (F : Set ℚ) = AddSubgroup.zmultiples c := by
  let H := AddSubgroup.closure (F : Set ℚ)
  let N := ∏ q ∈ F, q.den
  let f := divideInteger (N : ℚ)
  have hN : 0 < N := Finset.prod_pos (fun _ _ => Rat.den_pos _)
  have inRange : (F : Set ℚ) ⊆ f.range := by
    intro q hq
    have div : q.den ∣ N := Finset.dvd_prod_of_mem _ hq
    obtain ⟨r, hr⟩ := div
    refine ⟨q.num * (r : ℤ), ?_⟩
    change ((q.num * (r : ℤ) : ℤ) : ℚ) / (N : ℚ) = q
    have hrq : (N : ℚ) = (q.den : ℚ) * (r : ℚ) := by exact_mod_cast hr
    have hr0 : (r : ℚ) ≠ 0 := by
      intro he
      have hh : (N : ℚ) = 0 := by rw [hrq, he, mul_zero]
      exact (ne_of_gt hN) (by exact_mod_cast hh)
    rw [Int.cast_mul, Int.cast_natCast, hrq, mul_div_mul_right _ _ hr0, Rat.num_div_den]
  have Hr : H ≤ f.range := (AddSubgroup.closure_le _).mpr inRange
  let A := H.comap f
  let := A.isAddCyclic
  obtain ⟨d, hd⟩ := IsAddCyclic.exists_zsmul_surjective (G := A)
  refine ⟨f d.val, le_antisymm ?_ ?_⟩
  · intro q hq
    obtain ⟨k, rfl⟩ := Hr hq
    have hk : k ∈ A := hq
    obtain ⟨m, hm⟩ := hd ⟨k, hk⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
    have he := congrArg (fun z : A => f z.val) hm
    simpa only [AddSubgroup.coe_zsmul, map_zsmul] using he
  · intro q hq
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    exact H.zsmul_mem d.property k

theorem rationalsNotFinitelyGenerated (F : Finset ℚ) :
    AddSubgroup.closure (F : Set ℚ) ≠ ⊤ := by
  intro h
  obtain ⟨c, hc⟩ := finiteRationalSubgroupIsCyclic F
  have everything (q : ℚ) : q ∈ AddSubgroup.zmultiples c := by rw [← hc, h]; trivial
  have nonzero : c ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (everything 1)
    rw [he, zsmul_zero] at hn
    norm_num at hn
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (everything (c / 2))
  rw [zsmul_eq_mul] at hm
  have hhalf : (m : ℚ) = 1 / 2 := by
    apply mul_right_cancel₀ nonzero
    rw [hm]
    ring
  have : (2 * m : ℤ) = 1 := by exact_mod_cast (show 2 * (m : ℚ) = 1 by linarith)
  omega

end Rationals

section Countability

private noncomputable def primeAt (n : ℕ) := Nat.nth Nat.Prime n
private theorem primeAtIsPrime (n : ℕ) : (primeAt n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
private theorem primeAtInjective : Function.Injective primeAt :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private noncomputable def primeCode : ℕ → List ℕ → ℕ
  | _, [] => 1
  | i, a :: as => primeAt i ^ (a + 1) * primeCode (i + 1) as

private theorem primeCodeNonzero (i : ℕ) (as : List ℕ) : primeCode i as ≠ 0 := by
  induction as generalizing i with
  | nil => simp [primeCode]
  | cons a as ih =>
    exact mul_ne_zero (pow_ne_zero _ (primeAtIsPrime i).ne_zero) (ih (i + 1))

private theorem factorBeforeCode (j i : ℕ) (h : j < i) (as : List ℕ) :
    (primeCode i as).factorization (primeAt j) = 0 := by
  induction as generalizing i with
  | nil => simp [primeCode]
  | cons a as ih =>
    rw [primeCode, Nat.factorization_mul (pow_ne_zero _ (primeAtIsPrime i).ne_zero)
      (primeCodeNonzero _ _), Finsupp.add_apply, (primeAtIsPrime i).factorization_pow,
      Finsupp.single_eq_of_ne (fun he => (ne_of_lt h) (primeAtInjective he)),
      ih (i + 1) (by omega), add_zero]

private theorem factorAtCodeHead (i a : ℕ) (as : List ℕ) :
    (primeCode i (a :: as)).factorization (primeAt i) = a + 1 := by
  rw [primeCode, Nat.factorization_mul (pow_ne_zero _ (primeAtIsPrime i).ne_zero)
    (primeCodeNonzero _ _), Finsupp.add_apply, (primeAtIsPrime i).factorization_pow,
    Finsupp.single_eq_same, factorBeforeCode i (i + 1) (Nat.lt_succ_self _), add_zero]

private theorem primeCodeInjective (i : ℕ) : Function.Injective (primeCode i) := by
  intro as bs he
  induction as generalizing i bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have fact := congrArg (fun x : ℕ => x.factorization (primeAt i)) he
      rw [factorAtCodeHead] at fact
      simp [primeCode] at fact
  | cons a as ih =>
    cases bs with
    | nil =>
      have fact := congrArg (fun x : ℕ => x.factorization (primeAt i)) he
      rw [factorAtCodeHead] at fact
      simp [primeCode] at fact
    | cons b bs =>
      have fact := congrArg (fun x : ℕ => x.factorization (primeAt i)) he
      rw [factorAtCodeHead, factorAtCodeHead] at fact
      have h : a = b := by omega
      subst b
      rw [primeCode, primeCode] at he
      have tail := Nat.eq_of_mul_eq_mul_left (pow_pos (primeAtIsPrime i).pos _) he
      rw [ih (i + 1) tail]

-- grp.foundations.countable-generation.proof-count-the-words
theorem countableGeneration (S : Set G) [Countable S] : Countable (closure S) := by
  obtain ⟨j, inj⟩ := exists_injective_nat S
  let letterNumber (l : Letter S) := 2 * j l.1 + if l.2 then 0 else 1
  have letterInj : Function.Injective letterNumber := by
    rintro ⟨s, a⟩ ⟨t, b⟩ he
    cases a <;> cases b <;> simp only [letterNumber, Bool.false_eq_true, ite_false, ite_true,
      add_zero] at he
    · have h : j s = j t := by omega
      rw [inj h]
    · omega
    · omega
    · have h : j s = j t := by omega
      rw [inj h]
  let code (w : Word S) := primeCode 0 (w.map letterNumber)
  have codeInj : Function.Injective code := (primeCodeInjective 0).comp (List.map_injective_iff.mpr letterInj)
  have : Countable (Word S) := codeInj.countable
  let evaluate (w : Word S) : closure S := ⟨wordValue w, wordsLieIn _ subset_closure w⟩
  have onto : Function.Surjective evaluate := by
    intro x
    have hx : x.val ∈ (closure S : Set G) := x.property
    rw [closureIsWords] at hx
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, Subtype.ext hw⟩
  exact onto.countable

end Countability

section AlternateProducts

private def alternatingProduct (H K : Subgroup G) (l : List (H × K)) : G :=
  (l.map fun p => p.1.val * p.2.val).prod

private theorem combineAdjacent (H K : Subgroup G) (u : List G) (h : ∀ a ∈ u, a ∈ H ∨ a ∈ K) :
    ∃ l : List (H × K), alternatingProduct H K l = u.prod := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons a u ih =>
    obtain ⟨l, hl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h a List.mem_cons_self with ha | ha
    · cases l with
      | nil =>
        refine ⟨[(⟨a, ha⟩, 1)], ?_⟩
        rw [List.prod_cons, ← hl]
        simp [alternatingProduct]
      | cons p l =>
        refine ⟨(⟨a * p.1.val, H.mul_mem ha p.1.property⟩, p.2) :: l, ?_⟩
        rw [List.prod_cons, ← hl]
        simp only [alternatingProduct, List.map_cons, List.prod_cons, mul_assoc]
    · refine ⟨(1, ⟨a, ha⟩) :: l, ?_⟩
      simp only [alternatingProduct, List.map_cons, List.prod_cons, OneMemClass.coe_one, one_mul]
      exact congrArg (a * ·) hl

theorem joinIsAlternatingProducts (H K : Subgroup G) :
    ((H ⊔ K : Subgroup G) : Set G) = Set.range (alternatingProduct H K) := by
  have he : closure ((H : Set G) ∪ K) = H ⊔ K := by rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [← he, closureIsWords]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    apply combineAdjacent H K (w.map letterValue)
    intro a ha
    obtain ⟨⟨s, b⟩, _, rfl⟩ := List.mem_map.mp ha
    cases b
    · exact s.property
    · rcases s.property with hh | hk
      · exact Or.inl (H.inv_mem hh)
      · exact Or.inr (K.inv_mem hk)
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons p l ih =>
      obtain ⟨w, hw⟩ := ih
      let h : ↥((H : Set G) ∪ (K : Set G)) := ⟨p.1.val, Or.inl p.1.property⟩
      let k : ↥((H : Set G) ∪ (K : Set G)) := ⟨p.2.val, Or.inr p.2.property⟩
      refine ⟨(h, false) :: (k, false) :: w, ?_⟩
      change p.1.val * (p.2.val * wordValue w) = (p.1.val * p.2.val) * alternatingProduct H K l
      rw [hw, mul_assoc]

end AlternateProducts

section Examples

open Equiv in
private def a : Perm (Fin 3) := swap 0 1
open Equiv in
private def b : Perm (Fin 3) := swap 1 2

-- grp.foundations.pair-four-and-six-and-two-transpositions
example : (4 : ℤ) - 6 = -2 ∧ 6 - 4 = 2 := by decide

private def sixWords : List (Equiv.Perm (Fin 3)) := [1, a, b, a*b, b*a, a*b*a]

theorem twoTranspositionsGenerate :
    closure ({a, b} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  let H := closure ({a, b} : Set (Equiv.Perm (Fin 3)))
  have ha : a ∈ H := subset_closure (by simp)
  have hb : b ∈ H := subset_closure (by simp)
  have words (p : Equiv.Perm (Fin 3)) (hp : p ∈ sixWords) : p ∈ H := by
    simp only [sixWords, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact ha
    · exact hb
    · exact H.mul_mem ha hb
    · exact H.mul_mem hb ha
    · exact H.mul_mem (H.mul_mem ha hb) ha
  have all : ∀ p : Equiv.Perm (Fin 3), ∃ q ∈ sixWords, ∀ i : Fin 3, p i = q i := by decide
  apply eq_top_iff.mpr
  intro p _
  obtain ⟨q, hq, he⟩ := all p
  have e : p = q := Equiv.ext he
  rw [e]
  exact words q hq

-- grp.foundations.eg-generated-subgroups-of-z
example : Int.gcd 4 6 = 2 ∧ Nat.gcd (Nat.gcd 6 10) 15 = 1 ∧ Int.gcd 6 10 = 2 ∧
    Int.gcd 6 15 = 3 ∧ Int.gcd 10 15 = 5 := by decide

-- grp.foundations.eg-units-mod-8
example : (3 : ZMod 8) * 5 = 7 ∧ (3 : ZMod 8) ^ (2 : ℕ) = 1 ∧
    (5 : ZMod 8) ^ (2 : ℕ) = 1 ∧ (7 : ZMod 8) ^ (2 : ℕ) = 1 ∧
    (List.range 4).map (fun n => (2 : ZMod 5) ^ (n + 1)) = [2,4,3,1] := by decide

-- grp.foundations.eg-words-name-elements-many-ways
example : (∀ x, (a * b * a) x = (b * a * b) x) ∧ (∀ x, (a * a) x = x) ∧
    (∀ x, ((a * b) * (a * b)) x = (b * a) x) := by decide

-- grp.foundations.false-join-is-product-set
example : (∀ x, (a * b) x = (![1,2,0] x : Fin 3)) ∧ (∀ x, (b * a) x = (![2,0,1] x : Fin 3)) ∧
    (a * b) 0 ≠ (b * a) 0 ∧ (a * b * a) 0 ≠ (a * b) 0 ∧ (a * b * a) 1 ≠ (b * a) 1 := by decide

-- x.grp.foundations.generated-subgroup.20, the two row operations used in the reduction
open Matrix in
example (a b c d k : ℤ) :
    (!![1,k;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![a,b;c,d] = !![a+k*c,b+k*d;c,d] ∧
    (!![1,0;k,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![a,b;c,d] = !![a,b;c+k*a,d+k*b] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Examples

section Schreier

-- x.grp.foundations.generated-subgroup.19(b), the rewriting step along a right transversal
theorem generateAlongRightTransversal (H : Subgroup G) (S T : Finset G)
    (generates : closure (S : Set G) = ⊤)
    (representative : G → G)
    (inTransversal : ∀ g, representative g ∈ T)
    (sameCoset : ∀ g, g * (representative g)⁻¹ ∈ H)
    (identityRepresentative : ∀ g ∈ H, representative g = 1)
    (rightStep : ∀ g x, representative (g * x) = representative (representative g * x)) :
    ∃ Y : Finset G, Y.card ≤ T.card * S.card ∧ closure (Y : Set G) = H := by
  classical
  let factor (p : G × G) := p.1 * p.2 * (representative (p.1 * p.2))⁻¹
  let Y := (T ×ˢ S).image factor
  let K := closure (Y : Set G)
  have size : Y.card ≤ T.card * S.card := by
    calc
      Y.card ≤ (T ×ˢ S).card := Finset.card_image_le
      _ = T.card * S.card := Finset.card_product _ _
  have small : K ≤ H := by
    apply closureMinimal
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    exact sameCoset (p.1 * p.2)
  have factorIn (t s : G) (ht : t ∈ T) (hs : s ∈ S) : factor (t, s) ∈ K :=
    subset_closure (Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs⟩, rfl⟩)
  let L (g : G) := g * (representative g)⁻¹ ∈ K
  have oneIn : L 1 := by
    simpa only [L, identityRepresentative 1 H.one_mem, inv_one, mul_one] using K.one_mem
  have positive (g s : G) (hs : s ∈ S) (hg : L g) : L (g * s) := by
    have piece := factorIn (representative g) s (inTransversal g) hs
    have he : g * s * (representative (g * s))⁻¹ =
        (g * (representative g)⁻¹) * factor (representative g, s) := by
      rw [rightStep g s]
      change _ = (g * (representative g)⁻¹) *
        (representative g * s * (representative (representative g * s))⁻¹)
      simp only [mul_assoc, inv_mul_cancel_left]
    change g * s * (representative (g * s))⁻¹ ∈ K
    rw [he]
    exact K.mul_mem hg piece
  have negative (g s : G) (hs : s ∈ S) (hg : L g) : L (g * s⁻¹) := by
    let t := representative (g * s⁻¹)
    have rep : representative (t * s) = representative g := by
      rw [← rightStep (g * s⁻¹) s, inv_mul_cancel_right]
    have piece := factorIn t s (inTransversal (g * s⁻¹)) hs
    have he : g * s⁻¹ * t⁻¹ =
        (g * (representative g)⁻¹) * (factor (t, s))⁻¹ := by
      change _ = _ * (t * s * (representative (t * s))⁻¹)⁻¹
      rw [rep, mul_inv_rev, mul_inv_rev, inv_inv]
      simp only [mul_assoc, inv_mul_cancel_left]
    change g * s⁻¹ * t⁻¹ ∈ K
    rw [he]
    exact K.mul_mem hg (K.inv_mem piece)
  have allWords (w : Word (S : Set G)) : L (wordValue w) := by
    induction w using List.reverseRecOn with
    | nil => exact oneIn
    | append_singleton w l ih =>
      rw [wordAppend]
      obtain ⟨s, b⟩ := l
      cases b
      · simpa only [wordValue, letterValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          Bool.false_eq_true, ite_false, mul_one] using positive (wordValue w) s.val s.property ih
      · simpa only [wordValue, letterValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          ite_true, mul_one] using negative (wordValue w) s.val s.property ih
  refine ⟨Y, size, le_antisymm small ?_⟩
  intro h hh
  have membership : h ∈ (closure (S : Set G) : Set G) := by rw [generates]; exact mem_top _
  rw [closureIsWords] at membership
  obtain ⟨w, hw⟩ := membership
  have inL := allWords w
  rw [hw] at inL
  simpa only [L, identityRepresentative h hh, inv_one, mul_one] using inL

end Schreier

end Arche.Lessons.Foundations.GeneratedSubgroup
