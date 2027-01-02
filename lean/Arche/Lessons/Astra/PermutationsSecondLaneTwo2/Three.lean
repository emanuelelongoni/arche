import Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Shared
import Mathlib

/-!
# Automorphisms preserving three-cycles

For the four-point argument, use Shared.dichotomy on the supports. The overlap,
relabeling, generation, extension and uniqueness arguments below are adapted from
the private lemmas of Arche.Lessons.Permutations.AutPreservingThreeCycles.
-/

namespace Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Three

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {a b c d e : α} {u v : Perm α}

-- order-detects-overlap
private structure Triple (g : Perm α) (a b c : α) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  first : g a = b
  second : g b = c
  third : g c = a
  fixed : ∀ t, t ≠ a → t ≠ b → t ≠ c → g t = t

omit [DecidableEq α] [Fintype α] in
private theorem Triple.rotate (h : Triple u a b c) : Triple u b c a :=
  ⟨h.bc, h.ab.symm, h.ac.symm, h.second, h.third, h.first,
    fun t tb tc ta => h.fixed t ta tb tc⟩

omit [Fintype α] in
private theorem tripleSwap (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Triple (swap a b * swap b c) a b c := by
  refine ⟨ab, ac, bc, ?_, ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne ab ac, swap_apply_left]
  · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ac.symm bc.symm]
  · rw [Perm.mul_apply, swap_apply_right, swap_apply_right]
  · intro t ta tb tc
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne tb tc, swap_apply_of_ne_of_ne ta tb]

omit [Fintype α] in
private theorem Triple.eq (h : Triple u a b c) : u = swap a b * swap b c := by
  ext t
  have k := tripleSwap h.ab h.ac h.bc
  by_cases ta : t = a
  · subst t; rw [h.first, k.first]
  by_cases tb : t = b
  · subst t; rw [h.second, k.second]
  by_cases tc : t = c
  · subst t; rw [h.third, k.third]
  rw [h.fixed t ta tb tc, k.fixed t ta tb tc]

private theorem Triple.cycle (h : Triple u a b c) : u.IsThreeCycle := by
  rw [h.eq, swap_comm a b]
  exact isThreeCycle_swap_mul_swap_same h.ab.symm h.bc h.ac

private theorem start (hu : u.IsThreeCycle) (ha : u a ≠ a) :
    ∃ b c, Triple u a b c := by
  have m := mem_supportFinset_iff.mpr ha
  have hn := hu.nodup_iff_mem_supportFinset.mpr m
  simp at hn
  refine ⟨u a, u (u a), ?_⟩
  have ht := tripleSwap (Ne.symm ha) hn.1.2 (u.injective.ne ha.symm)
  nth_rw 1 [hu.eq_swap_mul_swap_iff_mem_supportFinset.mpr m]
  exact ht

omit [Fintype α] in
private theorem fiveOrder (g : Perm α) (ab : a ≠ b)
    (ga : g a = b) (gb : g b = c) (gc : g c = d) (gd : g d = e) (ge : g e = a)
    (fix : ∀ t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → t ≠ e → g t = t) :
    orderOf g = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext t
    change g (g (g (g (g t)))) = t
    by_cases ta : t = a
    · subst t; rw [ga, gb, gc, gd, ge]
    by_cases tb : t = b
    · subst t; rw [gb, gc, gd, ge, ga]
    by_cases tc : t = c
    · subst t; rw [gc, gd, ge, ga, gb]
    by_cases td : t = d
    · subst t; rw [gd, ge, ga, gb, gc]
    by_cases te : t = e
    · subst t; rw [ge, ga, gb, gc, gd]
    simp [fix t ta tb tc td te]
  · intro h
    exact ab (by simpa [h] using ga)

private theorem disjointOrder {α : Type*} [Fintype α] [DecidableEq α] {a b u v : α}
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) :
    orderOf (swap a b * swap u v) = 2 := by
  have hc : Commute (swap a b) (swap u v) := by
    change swap a b * swap u v = swap u v * swap a b
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne au.symm bu.symm,
      swap_apply_of_ne_of_ne av.symm bv.symm]
  apply orderOf_eq_prime
  · rw [hc.mul_pow, sq, sq, swap_mul_self, swap_mul_self, one_mul]
  intro he
  have := congrArg (fun g : Perm α => g a) he
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne au av, swap_apply_left, one_apply] at this
  exact ab this.symm

private theorem sameOrder (h : Triple u a b c) (k : Triple v a b d) (cd : c ≠ d) :
    orderOf (u * v) = 2 := by
  have he : u * v = swap a c * swap b d := by
    rw [h.eq, k.eq, ← mul_assoc, swap_comm a b, swap_comm b c, swap_mul_swap_mul_swap h.bc.symm h.ac.symm]
  rw [he]
  exact disjointOrder h.ac h.ab k.ac h.bc.symm cd

private theorem oppositeOrder (h : Triple u a b c) (k : Triple v a d b) (cd : c ≠ d) :
    orderOf (u * v) = 3 := by
  have ht : Triple (u * v) a d c := by
    refine ⟨k.ab, h.ac, cd.symm, ?_, ?_, ?_, ?_⟩
    · rw [Perm.mul_apply, k.first, h.fixed d k.ab.symm k.bc cd.symm]
    · rw [Perm.mul_apply, k.second, h.second]
    · rw [Perm.mul_apply, k.fixed c h.ac.symm cd h.bc.symm, h.third]
    · intro t ta td tc
      by_cases tb : t = b
      · subst t; rw [Perm.mul_apply, k.third, h.first]
      rw [Perm.mul_apply, k.fixed t ta td tb, h.fixed t ta tb tc]
  exact ht.cycle.orderOf

private theorem oriented (h : Triple u a b c) (hv : v.IsThreeCycle)
    (va : v a ≠ a) (vb : v b ≠ b) (ho : orderOf (u * v) = 2) :
    ∃ d, Triple v a b d ∧ c ≠ d := by
  obtain ⟨p, q, k⟩ := start hv va
  rcases (show b = p ∨ b = q by
    by_contra! hh
    exact vb (k.fixed b h.ab.symm hh.1 hh.2)) with rfl | rfl
  · by_cases eq : c = q
    · subst q
      have vu := k.eq.trans h.eq.symm
      rw [vu, (IsThreeCycle.isThreeCycle_sq h.cycle).orderOf] at ho
      contradiction
    exact ⟨q, k, eq⟩
  · by_cases eq : c = p
    · subst p
      have vu : v = u⁻¹ := by
        rw [k.eq, h.rotate.eq, mul_inv_rev, swap_inv, swap_inv, swap_comm c a,
          swap_comm b c]
      rw [vu, mul_inv_cancel, orderOf_one] at ho
      contradiction
    rw [oppositeOrder h k eq] at ho
    contradiction

private theorem overlap (hu : u.IsThreeCycle) (hv : v.IsThreeCycle)
    (ho : orderOf (u * v) = 2) :
    ∃ a b c d, Triple u a b c ∧ Triple v a b d ∧ c ≠ d := by
  -- No common point gives lcm(3,3).
  obtain ⟨a, ua, va⟩ : ∃ a, u a ≠ a ∧ v a ≠ a := by
    by_contra! hn
    have hd : Perm.Disjoint u v := fun t => or_iff_not_imp_left.mpr (hn t)
    rw [hd.orderOf, hu.orderOf, hv.orderOf] at ho
    exact (by decide : Nat.lcm 3 3 ≠ 2) ho
  obtain ⟨b, c, h⟩ := start hu ua
  by_cases vb : v b = b
  · by_cases vc : v c = c
    · -- Just a in common gives (a d e b c).
      obtain ⟨d, e, k⟩ := start hv va
      have db : d ≠ b := fun he => h.ab (v.injective (k.first.trans (he.trans vb.symm)))
      have dc : d ≠ c := fun he => h.ac (v.injective (k.first.trans (he.trans vc.symm)))
      have eb : e ≠ b := fun he => db (v.injective (k.second.trans (he.trans vb.symm)))
      have ec : e ≠ c := fun he => dc (v.injective (k.second.trans (he.trans vc.symm)))
      have hf : orderOf (u * v) = 5 := by
        apply fiveOrder (c := e) (d := b) (e := c) _ k.ab
        · rw [Perm.mul_apply, k.first, h.fixed d k.ab.symm db dc]
        · rw [Perm.mul_apply, k.second, h.fixed e k.ac.symm eb ec]
        · rw [Perm.mul_apply, k.third, h.first]
        · rw [Perm.mul_apply, vb, h.second]
        · rw [Perm.mul_apply, vc, h.third]
        intro t ta td te tb tc
        rw [Perm.mul_apply, k.fixed t ta td te, h.fixed t ta tb tc]
      omega
    -- Three common points or two, tested in oriented.
    obtain ⟨d, k, hd⟩ := oriented h.rotate.rotate hv vc va ho
    exact ⟨c, a, b, d, h.rotate.rotate, k, hd⟩
  obtain ⟨d, k, hd⟩ := oriented h hv va vb ho
  exact ⟨a, b, c, d, h, k, hd⟩

omit [Fintype α] in
private theorem Triple.points (h : Triple u a b c) (t : α) :
    u t ≠ t ↔ t = a ∨ t = b ∨ t = c := by
  constructor
  · intro hm
    by_contra! hn
    exact hm (h.fixed _ hn.1 hn.2.1 hn.2.2)
  · rintro (rfl | rfl | rfl)
    · rw [h.first]; exact h.ab.symm
    · rw [h.second]; exact h.bc.symm
    · rw [h.third]; exact h.ac

private theorem meetTwo (hu : u.IsThreeCycle) (hv : v.IsThreeCycle)
    (ho : orderOf (u * v) = 2) : (u.supportFinset ∩ v.supportFinset).card = 2 := by
  obtain ⟨a,b,c,d,h,k,cd⟩ := overlap hu hv ho
  have he : u.supportFinset ∩ v.supportFinset = {a,b} := by
    ext x
    simp only [Finset.mem_inter,mem_supportFinset_iff,h.points,k.points,
      Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [he]
  simp [h.ab]

/-- Apply the set dichotomy to the moved triples. In the four-point case
the size argument below leaves just the first two triples. -/
private theorem commonPair {I : Type*} (i : I) (y : I → Perm α)
    (hy : ∀ t, (y t).IsThreeCycle)
    (pair : ∀ t r, t ≠ r → orderOf (y t * y r) = 2)
    (small : ∀ Q : Finset α, Q.card = 4 → (∀ t, (y t).supportFinset ⊆ Q) →
      ∀ j t, i ≠ j → i ≠ t → j ≠ t → False) :
    ∃ (a b : α) (tips : I → α), a ≠ b ∧ (∀ t, Triple (y t) a b (tips t)) ∧
      Function.Injective tips := by
  have shape : ∃ a b, ∀ t, ∃ c, Triple (y t) a b c := by
    by_cases hj : ∃ j, i ≠ j
    · obtain ⟨j, ij⟩ := hj
      obtain ⟨a,b,c,d,h,k,cd⟩ := overlap (hy i) (hy j) (pair i j ij)
      let M (t : I) := (y t).supportFinset
      have size (t : I) : (M t).card = 2+1 := (hy t).card_supportFinset
      have meet (t r : I) (tr : t ≠ r) : (M t ∩ M r).card = 2 :=
        meetTwo (hy t) (hy r) (pair t r tr)
      have dich := Shared.dichotomy M i j ij size meet
      refine ⟨a,b,fun t => ?_⟩
      by_cases it : i = t
      · subst t; exact ⟨c,h⟩
      by_cases jt : j = t
      · subst t; exact ⟨d,k⟩
      rcases dich with star | four
      · have common (x : α) (hx : x = a ∨ x = b) : y t x ≠ x := by
          apply mem_supportFinset_iff.mp
          apply star t
          exact Finset.mem_inter.mpr
            ⟨mem_supportFinset_iff.mpr ((h.points x).mpr (by tauto)),
              mem_supportFinset_iff.mpr ((k.points x).mpr (by tauto))⟩
        obtain ⟨e,he,_⟩ := oriented h (hy t) (common a (Or.inl rfl))
          (common b (Or.inr rfl)) (pair i t it)
        exact ⟨e,he⟩
      · have card := Finset.card_union_add_card_inter (M i) (M j)
        rw [size,size,meet i j ij] at card
        exact (small _ (by omega : (M i ∪ M j).card = 4) four j t ij it jt).elim
    push Not at hj
    obtain ⟨a, ha⟩ : ∃ a, y i a ≠ a := by
      by_contra! h
      exact (hy i).ne_one (Equiv.ext h)
    obtain ⟨b,c,h⟩ := start (hy i) ha
    exact ⟨a,b,fun t => ⟨c, by rw [← hj t]; exact h⟩⟩
  obtain ⟨a,b,hs⟩ := shape
  choose tips ht using hs
  refine ⟨a,b,tips,(ht i).ab,ht,?_⟩
  intro t r eq
  by_contra ne
  exact (oriented (ht t) (hy r) (by rw [(ht r).first]; exact (ht r).ab.symm)
    (by rw [(ht r).second]; exact (ht r).bc.symm) (pair t r ne)).elim fun d hd =>
      hd.2 (eq.trans ((ht r).second.symm.trans hd.1.second))

-- relabel
private theorem relabel (o p : α) (op : o ≠ p)
    (tips : {t : α // o ≠ t ∧ p ≠ t} → α) (inj : Function.Injective tips)
    (ab : a ≠ b) (away : ∀ t, a ≠ tips t ∧ b ≠ tips t) :
    ∃ σ : Perm α, σ o = a ∧ σ p = b ∧ ∀ t, σ t.val = tips t := by
  let f (t : α) : α := if ho : o = t then a else if hp : p = t then b else tips ⟨t,ho,hp⟩
  have fo : f o = a := by simp [f]
  have fp : f p = b := by simp [f,op]
  have ft (t : {t : α // o ≠ t ∧ p ≠ t}) : f t.val = tips t := by
    simp [f,t.property.1,t.property.2]
  have fa (t : α) (h : o ≠ t) : a ≠ f t := by
    by_cases hp : p = t
    · subst t; rwa [fp]
    rw [ft ⟨t,h,hp⟩]
    exact (away _).1
  have fb (t : α) (h : p ≠ t) : b ≠ f t := by
    by_cases ho : o = t
    · subst t; rw [fo]; exact ab.symm
    rw [ft ⟨t,ho,h⟩]
    exact (away _).2
  have hf : Function.Injective f := by
    intro x y he
    by_cases ox : o = x
    · subst x; by_contra h; exact fa y h (fo.symm.trans he)
    by_cases oy : o = y
    · subst y; exact (fa x ox (fo.symm.trans he.symm)).elim
    by_cases px : p = x
    · subst x; by_contra h; exact fb y h (fp.symm.trans he)
    by_cases py : p = y
    · subst y; exact (fb x px (fp.symm.trans he.symm)).elim
    rw [ft ⟨x,ox,px⟩, ft ⟨y,oy,py⟩] at he
    exact congrArg Subtype.val (inj he)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fo,fp,ft⟩

-- generators. Quoted result: grp.permutations.smaller-generating-sets-of-an (1).
private theorem fixedPair (H : Subgroup (Perm α)) (o p : α) (_op : o ≠ p)
    (star : ∀ t, o ≠ t → p ≠ t → swap o p * swap p t ∈ H) :
    alternatingGroup α ≤ H := by
  have allTips (t : α) (pt : p ≠ t) : swap o p * swap p t ∈ H := by
    by_cases ot : o = t
    · subst t; rw [swap_comm p o, swap_mul_self]; exact H.one_mem
    exact star t ot pt
  have anchor (x y : α) (px : p ≠ x) (py : p ≠ y) :
      swap x p * swap p y ∈ H := by
    have hm := H.mul_mem (H.inv_mem (allTips x px)) (allTips y py)
    rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, swap_mul_self_mul, swap_comm p x] at hm
    exact hm
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
    by_contra! h
    exact hg.ne_one (Equiv.ext h)
  obtain ⟨y,z,h⟩ := start hg hx
  by_cases px : p = x
  · subst x; rw [h.rotate.rotate.eq]; exact anchor _ _ h.ac h.ab
  by_cases py : p = y
  · subst y; rw [h.eq]; exact anchor _ _ h.ab.symm h.bc
  by_cases pz : p = z
  · subst z; rw [h.rotate.eq]; exact anchor _ _ h.bc.symm h.ac.symm
  have h₁ := anchor y x py px
  have h₂ := anchor z y pz py
  rw [(tripleSwap (Ne.symm py) h.ab.symm px).rotate.rotate.eq] at h₁
  rw [(tripleSwap (Ne.symm pz) h.bc.symm py).rotate.eq] at h₂
  have hm := H.mul_mem h₁ h₂
  rw [mul_assoc, swap_comm y p, swap_mul_self_mul] at hm
  rw [h.eq]
  exact hm

variable {n : ℕ}

/-- If the generators are all even and supported on Q, so is the entire image.
Restrict to Q to get an injection into its alternating group. -/
private theorem tooLarge (hn : 5 ≤ n)
    (f : alternatingGroup (Fin n) →* Perm (Fin n)) (inj : Function.Injective f)
    (Q : Finset (Fin n)) (hQ : Q.card = 4)
    (hf : ∀ x, f x ∈ (alternatingGroup Q).map (Perm.ofSubtype : Perm Q →* Perm (Fin n))) :
    False := by
  have pre (x) : ∃ y : alternatingGroup Q, Perm.ofSubtype (y : Perm Q) = f x := by
    obtain ⟨y,hy,he⟩ := hf x
    exact ⟨⟨y,hy⟩,he⟩
  choose r hr using pre
  have ri : Function.Injective r := by
    intro x y he
    apply inj
    rw [← hr x, ← hr y, he]
  have hcard := Fintype.card_le_of_injective r ri
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using
    (show 1 < n by omega))
  have : Nontrivial (↥Q) := Fintype.one_lt_card_iff_nontrivial.mp (by simp [hQ])
  rw [card_alternatingGroup,card_alternatingGroup,Fintype.card_fin,Fintype.card_coe,hQ] at hcard
  have large : 60 ≤ n.factorial / 2 := by
    change Nat.factorial 5 / 2 ≤ _
    exact Nat.div_le_div_right (Nat.factorial_le hn)
  have bound : n.factorial / 2 ≤ 12 := hcard
  omega

private theorem onAlternating (hn : 3 ≤ n)
    (f : alternatingGroup (Fin n) →* Perm (Fin n)) (inj : Function.Injective f)
    (pres : ∀ g : alternatingGroup (Fin n), (g : Perm (Fin n)).IsThreeCycle → (f g).IsThreeCycle) :
    ∃ σ : Perm (Fin n), ∀ g, f g = σ * (g : Perm (Fin n)) * σ⁻¹ := by
  let o : Fin n := ⟨0, by omega⟩
  let p : Fin n := ⟨1, by omega⟩
  have op : o ≠ p := by simp [o,p]
  let I := {t : Fin n // o ≠ t ∧ p ≠ t}
  let i : I := ⟨⟨2, by omega⟩, by simp [o,p]⟩
  let x (t : I) : alternatingGroup (Fin n) :=
    ⟨swap o p * swap p t.val, (tripleSwap op t.property.1 t.property.2).cycle.mem_alternatingGroup⟩
  have hx (t : I) : Triple (x t : Perm (Fin n)) o p t.val :=
    tripleSwap op t.property.1 t.property.2
  let y (t : I) := f (x t)
  have hy (t : I) := pres (x t) (hx t).cycle
  -- common-pair: transport order two through the injection.
  have pair (t r : I) (tr : t ≠ r) : orderOf (y t * y r) = 2 := by
    unfold y
    rw [← map_mul, orderOf_injective f inj, ← Subgroup.orderOf_coe]
    exact sameOrder (hx t) (hx r) (fun h => tr (Subtype.ext h))
  have small (Q : Finset (Fin n)) (hQ : Q.card = 4)
      (hs : ∀ t, (y t).supportFinset ⊆ Q) (j t : I)
      (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t) : False := by
    have h5 : 5 ≤ n := by
      have j0 := j.property.1
      have j1 := j.property.2
      have t0 := t.property.1
      have t1 := t.property.2
      have j2 : i.val ≠ j.val := fun h => ij (Subtype.ext h)
      have t2 : i.val ≠ t.val := fun h => it (Subtype.ext h)
      have jt' : j.val ≠ t.val := fun h => jt (Subtype.ext h)
      simp only [i,o,p,ne_eq,Fin.ext_iff] at j2 t2 j0 j1 t0 t1 jt'
      omega
    let A := alternatingGroup (Fin n)
    let B := (alternatingGroup Q).map (Perm.ofSubtype : Perm Q →* Perm (Fin n))
    let H := B.comap f
    have hA : A ≤ H.map A.subtype := by
      apply fixedPair _ o p op
      intro r hr hr'
      let z : I := ⟨r,hr,hr'⟩
      refine ⟨x z,?_,rfl⟩
      change y z ∈ (alternatingGroup Q).map (Perm.ofSubtype : Perm Q →* Perm (Fin n))
      rw [alternatingGroup.map_ofSubtype]
      exact ⟨Perm.mem_range_ofSubtype_iff.mpr (hs z),(hy z).mem_alternatingGroup⟩
    apply tooLarge h5 f inj Q hQ
    intro g
    obtain ⟨z,hz,hzg⟩ := hA g.property
    have e : z = g := Subtype.ext hzg
    subst z
    exact hz
  obtain ⟨a,b,tips,ab,ht,hi⟩ := commonPair i y hy pair small
  -- relabel
  obtain ⟨σ,so,sp,st⟩ := relabel o p op tips hi ab (fun t => ⟨(ht t).ac,(ht t).bc⟩)
  have agree (t : I) : f (x t) = σ * (x t : Perm (Fin n)) * σ⁻¹ := by
    change y t = _
    rw [(ht t).eq, (hx t).eq, ← so, ← sp, ← st t, swap_apply_apply, swap_apply_apply]
    group
  -- generators: map the subgroup of agreement into the ambient symmetric group.
  let A := alternatingGroup (Fin n)
  let H := f.eqLocus ((MulAut.conj σ).toMonoidHom.comp A.subtype)
  have le : A ≤ H.map A.subtype := by
    apply fixedPair _ o p op
    intro t ot pt
    exact ⟨x ⟨t,ot,pt⟩, agree ⟨t,ot,pt⟩, rfl⟩
  refine ⟨σ, fun g => ?_⟩
  obtain ⟨z,hz,hzg⟩ := le g.property
  have eq : z = g := Subtype.ext hzg
  subst z
  exact hz

-- Centralizer argument from Arche.Lessons.Permutations.AutOfSn.
namespace AutOfSn
/-- Source: grp.permutations.centraliser-of-an-in-sn.
four-points: take a moved point and two points outside it and its image. -/
private theorem fourPoints {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (g : Perm α) (hg : g ≠ 1) :
    ∃ i j k l, g i = j ∧ j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra! h
    exact hg (Equiv.ext h)
  have existsOutside (s : Finset α) (hs : s.card ≤ 3) : ∃ t, t ∉ s := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : Fintype.card α ≤ s.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun t _ => h t
    omega
  obtain ⟨k, hk⟩ := existsOutside {i, g i} (Finset.card_le_two.trans (by decide))
  obtain ⟨l, hl⟩ := existsOutside {i, g i, k} (by
    calc
      _ ≤ ({g i, k} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by have := Finset.card_le_two (a := g i) (b := k); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  exact ⟨i, g i, k, l, rfl, hi, hk.1, hk.2, hl⟩

-- three-cycle (core): x = (j k l), so the two products disagree at i.
private theorem eqOneOfCommutesWithThreeCycles {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (g : Perm α)
    (hcomm : ∀ x : Perm α, x.IsThreeCycle → Commute g x) : g = 1 := by
  by_contra hg
  obtain ⟨i, j, k, l, hij, hji, hki, hkj, hli, hlj, hlk⟩ := fourPoints hcard g hg
  let x := swap j l * swap j k
  have three : x.IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same hlj.symm hkj.symm hlk
  have action : x j = k ∧ x k = l ∧ x l = j ∧ x i = i := by
    simp only [x, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hkj hlk.symm, swap_apply_of_ne_of_ne hlj hlk,
      swap_apply_of_ne_of_ne hji.symm hki.symm, swap_apply_of_ne_of_ne hji.symm hli.symm,
      and_self]
  have gx : (g * x) i = j := by rw [Perm.mul_apply, action.2.2.2, hij]
  have xg : (x * g) i = k := by rw [Perm.mul_apply, hij, action.1]
  rw [(hcomm x three).eq, xg] at gx
  exact hkj gx

/-- Source: grp.permutations.centraliser-of-an-in-sn.
centraliser: the centraliser of the alternating subgroup is trivial. -/
private theorem centralizerAlternatingEqBot {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) :
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply eqOneOfCommutesWithThreeCycles hcard
  intro x hx
  exact (Subgroup.mem_centralizer_iff.mp hg x hx.mem_alternatingGroup).symm
end AutOfSn

-- extend
private theorem extend (hn : 4 ≤ n) (φ : MulAut (Perm (Fin n))) (σ : Perm (Fin n))
    (h : ∀ x : alternatingGroup (Fin n), φ x = σ * (x : Perm (Fin n)) * σ⁻¹) :
    ∀ g, φ g = σ * g * σ⁻¹ := by
  let ψ := φ.trans (MulAut.conj σ⁻¹)
  have fixes (x : Perm (Fin n)) (hx : x ∈ alternatingGroup (Fin n)) : ψ x = x := by
    change σ⁻¹ * φ x * (σ⁻¹)⁻¹ = x
    have he : φ x = σ * x * σ⁻¹ := h ⟨x,hx⟩
    rw [he]; group
  intro g
  have central : g⁻¹ * ψ g ∈ Subgroup.centralizer (alternatingGroup (Fin n) : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have eq := fixes (g * x * g⁻¹)
      ((inferInstance : (alternatingGroup (Fin n)).Normal).conj_mem x hx g)
    rw [map_mul, map_mul, map_inv, fixes x hx] at eq
    calc
      x * (g⁻¹ * ψ g) = g⁻¹ * (g * x * g⁻¹) * ψ g := by group
      _ = g⁻¹ * (ψ g * x * (ψ g)⁻¹) * ψ g := by rw [← eq]
      _ = g⁻¹ * ψ g * x := by group
  rw [AutOfSn.centralizerAlternatingEqBot (by simpa using hn), Subgroup.mem_bot] at central
  have he : σ⁻¹ * φ g * (σ⁻¹)⁻¹ = g := (inv_mul_eq_one.mp central).symm
  calc
    φ g = σ * (σ⁻¹ * φ g * (σ⁻¹)⁻¹) * σ⁻¹ := by group
    _ = _ := by rw [he]

-- unique
private theorem unique (hn : 4 ≤ n) (σ τ : Perm (Fin n))
    (h : ∀ x : alternatingGroup (Fin n),
      σ * (x : Perm (Fin n)) * σ⁻¹ = τ * (x : Perm (Fin n)) * τ⁻¹) : τ = σ := by
  have central : σ⁻¹ * τ ∈ Subgroup.centralizer (alternatingGroup (Fin n) : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have eq : σ * x * σ⁻¹ = τ * x * τ⁻¹ := h ⟨x,hx⟩
    calc
      x * (σ⁻¹ * τ) = σ⁻¹ * (σ * x * σ⁻¹) * τ := by group
      _ = σ⁻¹ * (τ * x * τ⁻¹) * τ := by rw [eq]
      _ = σ⁻¹ * τ * x := by group
  rw [AutOfSn.centralizerAlternatingEqBot (by simpa using hn), Subgroup.mem_bot] at central
  exact (inv_mul_eq_one.mp central).symm

theorem tooLargeForFourPoints (n : ℕ) :
    (3 ≤ n → ∀ φ : MulAut (alternatingGroup (Fin n)),
      (∀ g : alternatingGroup (Fin n), (g : Perm (Fin n)).IsThreeCycle → (φ g : Perm (Fin n)).IsThreeCycle) →
      ∃ σ : Perm (Fin n), (∀ g, (φ g : Perm (Fin n)) = σ * (g : Perm (Fin n)) * σ⁻¹) ∧
        (4 ≤ n → ∀ τ : Perm (Fin n),
          (∀ g, (φ g : Perm (Fin n)) = τ * (g : Perm (Fin n)) * τ⁻¹) → τ = σ)) ∧
    (4 ≤ n → ∀ φ : MulAut (Perm (Fin n)),
      (∀ g, g.IsThreeCycle → (φ g).IsThreeCycle) →
      ∃! σ : Perm (Fin n), ∀ g, φ g = σ * g * σ⁻¹) := by
  constructor
  · intro hn φ hp
    obtain ⟨σ,h⟩ := onAlternating hn ((alternatingGroup (Fin n)).subtype.comp φ.toMonoidHom)
      (Subtype.coe_injective.comp φ.injective) hp
    exact ⟨σ,h,fun h4 τ ht => unique h4 σ τ (fun x => (h x).symm.trans (ht x))⟩
  · intro hn φ hp
    obtain ⟨σ,h⟩ := onAlternating (n := n) (by omega)
      (φ.toMonoidHom.comp (alternatingGroup (Fin n)).subtype)
      (φ.injective.comp Subtype.coe_injective) (fun g => hp g)
    exact ⟨σ,extend hn φ σ h,fun τ ht => unique hn σ τ (fun x => (h x).symm.trans (ht x))⟩

/-- For n ≥ 4, every odd permutation induces a non-inner automorphism of
the alternating group preserving three-cycles. A transposition supplies one. -/
theorem oddNotInner (hn : 4 ≤ n) :
    (∃ σ : Perm (Fin n), σ ∉ alternatingGroup (Fin n)) ∧
    ∀ σ : Perm (Fin n), σ ∉ alternatingGroup (Fin n) →
      (∀ g : alternatingGroup (Fin n), (g : Perm (Fin n)).IsThreeCycle →
        (MulAut.conjNormal σ g : Perm (Fin n)).IsThreeCycle) ∧
      MulAut.conjNormal σ ∉ (MulAut.conj : alternatingGroup (Fin n) →* _).range := by
  constructor
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    refine ⟨swap i j, ?_⟩
    rw [mem_alternatingGroup, sign_swap (by simp [i,j])]
    decide
  intro σ hσ
  constructor
  · intro g hg
    rw [MulAut.conjNormal_apply, IsThreeCycle, cycleType_conj]
    exact hg
  · rintro ⟨τ,hτ⟩
    have e := unique hn σ τ.val (fun g => by
      rw [← MulAut.conjNormal_apply, ← hτ]
      rfl)
    exact hσ (e ▸ τ.property)

end Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Three
