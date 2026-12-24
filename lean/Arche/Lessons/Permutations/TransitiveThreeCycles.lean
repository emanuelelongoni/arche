import Mathlib

namespace Arche.Lessons.Permutations.TransitiveThreeCycles

open Equiv Equiv.Perm Subgroup

variable {α : Type*} [DecidableEq α] {H : Subgroup (Perm α)} {a b x y z : α}

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
For distinct anchors a,b this is the largest full set containing them.
Repeated endpoints give the identity, so only b needs a separate exception. -/
private def region (H : Subgroup (Perm α)) (a b : α) : Set α :=
  {x | x ≠ b → swap a b * swap b x ∈ H}

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem left_mem : a ∈ region H a b := by
  intro _
  rw [swap_comm b a, swap_mul_self]
  exact H.one_mem

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem right_mem : b ∈ region H a b := fun h => (h rfl).elim

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Exchanging the anchors reverses the orientation of a triple. -/
private theorem flip_mem (hx : x ∈ region H a b) : x ∈ region H b a := by
  intro hxa
  by_cases hxb : x = b
  · subst x
    exact left_mem hxa
  have he : swap b a * swap a x = (swap a b * swap b x)⁻¹ := by
    rw [mul_inv_rev, swap_inv, swap_inv, swap_comm b a, mul_swap_eq_swap_mul,
      swap_apply_left, swap_apply_of_ne_of_ne hxa hxb]
  rw [he]
  exact H.inv_mem (hx hxb)

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Cancel the common swap to change the first anchor. -/
private theorem change_first (hx : x ∈ region H a b) (hxb : x ≠ b) :
    region H a b ⊆ region H x b := by
  intro y hy hyb
  have h := H.mul_mem (H.inv_mem (hx hxb)) (hy hyb)
  rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, swap_mul_self_mul, swap_comm b x] at h
  exact h

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
This proves the fixed-pair generation step directly, without renumbering.
Any two distinct points of the region can serve as anchors. -/
private theorem reanchor (hx : x ∈ region H a b) (hy : y ∈ region H a b)
    (hxy : x ≠ y) : region H a b ⊆ region H x y := by
  by_cases hxb : x = b
  · subst x
    exact fun _ hz => flip_mem (change_first hy hxy.symm hz)
  have sub := change_first hx hxb
  exact fun _ hz => flip_mem (change_first (flip_mem (sub hy)) hxy.symm (flip_mem (sub hz)))

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 2. A triple on two internal points cannot take us outside this region. -/
private theorem absorb (hab : a ≠ b) (hx : x ∈ region H a b) (hy : y ∈ region H a b)
    (hxy : x ≠ y) (hz : z ∈ region H x y) : z ∈ region H a b := by
  have sub := reanchor hx hy hxy
  exact reanchor (sub left_mem) (sub right_mem) hab hz

variable [Fintype α]

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 3. Instead of multiplying two exterior cycles, conjugate an internal
cycle by the crossing generator. It fixes both other internal points. -/
private theorem preserve (hab : a ≠ b) {c : α} (hc : c ∈ region H a b)
    (hca : c ≠ a) (hcb : c ≠ b) {t : Perm α} (ht : t.IsThreeCycle) (hm : t ∈ H)
    (hx : x ∈ region H a b) : t x ∈ region H a b := by
  by_contra hout
  have htx : t x ≠ x := fun e => hout (e.symm ▸ hx)
  let y := t⁻¹ x
  have ty : t y = x := by simp [y]
  have hyx : y ≠ x := fun e => htx (e ▸ ty : t x = x)
  have hy : y ∈ t.supportFinset := mem_supportFinset_iff.mpr (by rw [ty]; exact hyx.symm)
  by_cases hin : y ∈ region H a b
  · -- Two points inside: t = (y x (t x)).
    apply hout
    apply absorb hab hin hx hyx
    intro _
    have eq := ht.eq_swap_mul_swap_iff_mem_supportFinset.mpr hy
    rw [ty] at eq
    exact eq ▸ hm
  have fixpoint : ∀ p ∈ region H a b, p ≠ x → t p = p := by
    intro p hp hpx
    by_contra h
    have hs := mem_supportFinset_iff.mpr h
    rw [ht.supportFinset_eq_iff_mem_supportFinset.mpr hy, ty] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with e | e | e
    · exact hin (e ▸ hp)
    · exact hpx e
    · exact hout (e ▸ hp)
  obtain ⟨p, q, hp, hq, hpq, hpx, hqx⟩ :
      ∃ p q, p ∈ region H a b ∧ q ∈ region H a b ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x := by
    by_cases ha : a = x
    · exact ⟨b, c, right_mem, hc, hcb.symm, ha ▸ hab.symm, ha ▸ hca⟩
    by_cases hb : b = x
    · exact ⟨a, c, left_mem, hc, hca.symm, ha, hb ▸ hcb⟩
    exact ⟨a, b, left_mem, right_mem, hab, ha, hb⟩
  apply hout
  apply absorb hab hp hq hpq
  intro _
  have h := H.mul_mem (H.mul_mem hm (reanchor hp hq hpq hx hqx.symm)) (H.inv_mem hm)
  rw [← mul_assoc, mul_swap_eq_swap_mul t p q, mul_assoc _ t (swap q x),
    mul_swap_eq_swap_mul t q x,
    ← mul_assoc, mul_inv_cancel_right, fixpoint p hp hpx, fixpoint q hq hqx] at h
  exact h


/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 1. The largest full set through two points of a generator is invariant
under every word in the generators, so transitivity fills the whole type. -/
private theorem region_univ {T : Set (Perm α)} (hT : ∀ t ∈ T, IsThreeCycle t)
    (htr : MulAction.IsPretransitive (closure T) α) {t : Perm α} (ht : t ∈ T)
    (ha : a ∈ t.supportFinset) : region (closure T) a (t a) = Set.univ := by
  have hn := (hT t ht).nodup_iff_mem_supportFinset.mpr ha
  simp at hn
  have hc : t (t a) ∈ region (closure T) a (t a) := by
    intro _
    rw [← (hT t ht).eq_swap_mul_swap_iff_mem_supportFinset.mpr ha]
    exact subset_closure ht
  have stable : ∀ g ∈ closure T, ∀ x, g x ∈ region (closure T) a (t a) ↔
      x ∈ region (closure T) a (t a) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      intro x
      have step {v : Perm α} (hv : v.IsThreeCycle) (hm : v ∈ closure T) {p : α}
          (hp : p ∈ region (closure T) a (t a)) : v p ∈ region (closure T) a (t a) :=
        preserve (mem_supportFinset_iff.mp ha).symm hc (by grind)
          (mem_supportFinset_iff.mp (apply_mem_supportFinset.mpr ha)) hv hm hp
      constructor
      · intro hx
        simpa using step (hT u hu).inv ((closure T).inv_mem (subset_closure hu)) hx
      · exact step (hT u hu) (subset_closure hu)
    | one => exact fun _ => Iff.rfl
    | mul u v _ _ ihu ihv => exact fun x => (ihu (v x)).trans (ihv x)
    | inv u _ ihu =>
      intro x
      simpa using (ihu (u⁻¹ x)).symm
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨g, hg⟩ := htr.exists_smul_eq a x
  change (g : Perm α) a = x at hg
  rw [← hg]
  exact (stable g g.property a).mpr left_mem

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.
No lower bound on cardinality is needed. A putative 3-cycle in the target
already provides distinct points, so transitivity forces a generator. -/
theorem closure_eq_alternatingGroup (T : Set (Perm α)) (hT : ∀ t ∈ T, IsThreeCycle t)
    (htr : MulAction.IsPretransitive (closure T) α) :
    closure T = alternatingGroup α := by
  apply le_antisymm
  · rw [closure_le]
    exact fun t ht => (hT t ht).mem_alternatingGroup
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro g hg
  change IsThreeCycle g at hg
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by rw [hg.card_supportFinset]; decide)
  have hne : T.Nonempty := by
    by_contra he
    obtain ⟨u, hu⟩ := htr.exists_smul_eq x (g x)
    have hb : closure T = ⊥ := by rw [Set.not_nonempty_iff_eq_empty.mp he, Subgroup.closure_empty]
    have hm : (u : Perm α) = 1 := Subgroup.mem_bot.mp (hb ▸ u.property : (u : Perm α) ∈ (⊥ : Subgroup (Perm α)))
    change (u : Perm α) x = g x at hu
    rw [hm, Perm.one_apply] at hu
    exact mem_supportFinset_iff.mp hx hu.symm
  obtain ⟨t, ht⟩ := hne
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < t.supportFinset.card by
    rw [(hT t ht).card_supportFinset]; decide)
  have allmem : ∀ p, p ∈ region (closure T) a (t a) := by
    intro p
    rw [region_univ hT htr ht ha]
    trivial
  rw [hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr hx]
  exact reanchor (allmem x) (allmem (g x)) (mem_supportFinset_iff.mp hx).symm
    (allmem (g (g x))) (mem_supportFinset_iff.mp (apply_mem_supportFinset.mpr hx))


/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private def Full (H : Subgroup (Perm α)) (S : Finset α) : Prop :=
  ∀ g : Perm α, g.IsThreeCycle → g.supportFinset ⊆ S → g ∈ H

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem triple (d : [a,b,x].Nodup) :
    IsThreeCycle (swap a b * swap b x) := by
  rw [swap_comm a b]
  simp at d
  exact isThreeCycle_swap_mul_swap_same (by grind) (by grind) (by grind)

-- A cycle on these three points has just two possible orientations.
/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem orient {u : Perm α} (hu : u.IsThreeCycle)
    (hs : u.supportFinset = {a,b,x}) :
    u = swap a b * swap b x ∨ u = (swap a b * swap b x)⁻¹ := by
  have ha : a ∈ u.supportFinset := by simp [hs]
  have d := hu.nodup_iff_mem_supportFinset.mpr ha
  simp at d
  have diff := mem_supportFinset_iff.mp (apply_mem_supportFinset.mpr ha)
  have h₁ := apply_mem_supportFinset.mpr ha
  have h₂ := apply_mem_supportFinset.mpr h₁
  rw [hs] at h₁ h₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  have e := hu.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha
  by_cases f : u a = b
  · left
    rwa [show u (u a) = x by grind, f] at e
  right
  have f' : u a = x := by grind
  rw [show u (u a) = b by grind, f'] at e
  rw [mul_inv_rev, swap_inv, swap_inv, mul_swap_eq_swap_mul, swap_apply_left,
    swap_apply_of_ne_of_ne (show a ≠ b by grind) (show a ≠ x by grind), swap_comm b x]
  exact e

-- grp.permutations.smaller-generating-sets-of-an, part 1, on the numbered set.
-- Any subgroup containing the fixed-pair generators contains A_m.
private theorem numberedPair {m : ℕ} (K : Subgroup (Perm (Fin m))) (i j : Fin m)
    (gens : ∀ k, k ≠ i → k ≠ j → swap i j * swap j k ∈ K) :
    alternatingGroup (Fin m) ≤ K := by
  have allmem : ∀ p, p ∈ region K i j := by
    intro p
    by_cases h : p = i
    · subst p; exact left_mem
    exact gens p h
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro g (hg : g.IsThreeCycle)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by rw [hg.card_supportFinset]; decide)
  have hq := apply_mem_supportFinset.mpr hp
  rw [hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr hp]
  exact reanchor (allmem p) (allmem _) (mem_supportFinset_iff.mp hp).symm (allmem _) (mem_supportFinset_iff.mp hq)

-- The extension sends a swap to the swap of the corresponding labels.
omit [Fintype α] in
private theorem transportSwap {S : Finset α} (f : Fin S.card ≃ ↥S) (i j : Fin S.card) :
    extendDomainHom f (swap i j) = swap (f i).val (f j).val := by
  rw [extendDomainHom_apply]
  ext x
  by_cases hx : x ∈ S
  · obtain ⟨k,hk⟩ := f.surjective ⟨x,hx⟩
    have e : (f k).val = x := congrArg Subtype.val hk
    rw [← e, extendDomain_apply_image, swap_apply_def, swap_apply_def]
    simp only [Subtype.val_inj, f.injective.eq_iff]
    split_ifs <;> rfl
  · have ne (k) : x ≠ (f k).val := fun e => hx (e.symm ▸ (f k).property)
    rw [extendDomain_apply_not_subtype _ _ hx, swap_apply_of_ne_of_ne (ne i) (ne j)]

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem fixedPairOn {S : Finset α} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (star : ∀ y ∈ S, y ≠ a → y ≠ b → swap a b * swap b y ∈ H) : Full H S := by
  -- Number the points with a and b first (indices 0 and 1).
  have hm := Finset.one_lt_card.mpr ⟨a,ha,b,hb,ab⟩
  let i : Fin S.card := ⟨0, by omega⟩
  let j : Fin S.card := ⟨1, hm⟩
  have ij : i ≠ j := by intro e; have := congrArg Fin.val e; contradiction
  let A : ↥S := ⟨a,ha⟩
  let B : ↥S := ⟨b,hb⟩
  have AB : A ≠ B := fun h => ab (congrArg Subtype.val h)
  let e := S.equivFin.symm
  let d := e.trans (swap (e i) A)
  have di : d i = A := swap_apply_left _ _
  have dj : A ≠ d j := di ▸ d.injective.ne ij
  let f := d.trans (swap (d j) B)
  have fi : f i = A := by
    change swap (d j) B (d i) = A
    rw [di, swap_apply_of_ne_of_ne dj AB]
  have fj : f j = B := swap_apply_left _ _
  -- The preimage of H under σ ↦ σ̂ contains the fixed-pair generators.
  have gen : alternatingGroup (Fin S.card) ≤ H.comap (extendDomainHom f) := by
    apply numberedPair _ i j
    intro k ki kj
    rw [Subgroup.mem_comap, map_mul, transportSwap, transportSwap, fi, fj]
    exact star _ (f k).property (fun h => ki (f.injective ((Subtype.ext h : f k = A).trans fi.symm)))
      (fun h => kj (f.injective ((Subtype.ext h : f k = B).trans fj.symm)))
  -- Lift the three moved points to the numbered set and transport their cycle back.
  intro g hg hs
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by rw [hg.card_supportFinset]; decide)
  have hq := apply_mem_supportFinset.mpr hp
  obtain ⟨u,hu⟩ := f.surjective ⟨p,hs hp⟩
  obtain ⟨v,hv⟩ := f.surjective ⟨g p,hs hq⟩
  obtain ⟨w,hw⟩ := f.surjective ⟨g (g p),hs (apply_mem_supportFinset.mpr hq)⟩
  let t := swap u v * swap v w
  have back : extendDomainHom f t = g := by
    unfold t
    rw [map_mul, transportSwap, transportSwap, hu, hv, hw]
    exact (hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr hp).symm
  have ht : t.IsThreeCycle := by
    rw [← back, extendDomainHom_apply, IsThreeCycle, cycleType_extendDomain] at hg
    exact hg
  rw [← back]
  exact gen ht.mem_alternatingGroup

set_option maxHeartbeats 600000 in
/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
theorem growAFullSet (T : Set (Perm α)) (hT : ∀ t ∈ T, IsThreeCycle t)
    (htr : MulAction.IsPretransitive (closure T) α) (hn : 3 ≤ Fintype.card α) :
    closure T = alternatingGroup α := by
  classical
  let G := closure T
  -- inside-an
  have inside : G ≤ alternatingGroup α :=
    by unfold G; rw [closure_le]; exact fun t ht => (hT t ht).mem_alternatingGroup
  -- largest-full-set
  have largest : ∃ S : Finset α, Full G S ∧ 3 ≤ S.card ∧
      ∀ R : Finset α, Full G R → 3 ≤ R.card → R.card ≤ S.card := by
    have ne : T.Nonempty := by
      by_contra he
      obtain ⟨i,_,j,_,hij⟩ := Finset.one_lt_card.mp
        (show 1 < (Finset.univ : Finset α).card by rw [Finset.card_univ]; omega)
      obtain ⟨g,hg⟩ := htr.exists_smul_eq i j
      have bot : closure T = ⊥ := by rw [Set.not_nonempty_iff_eq_empty.mp he, Subgroup.closure_empty]
      have hm := Subgroup.mem_bot.mp (bot ▸ g.property : (g : Perm α) ∈ (⊥ : Subgroup (Perm α)))
      change (g : Perm α) i = j at hg
      rw [hm, Perm.one_apply] at hg
      exact hij hg
    obtain ⟨t,ht⟩ := ne
    have tc := hT t ht
    have seed : Full G t.supportFinset := by
      intro v hv sub
      have eq := Finset.eq_of_subset_of_card_le sub (by rw [hv.card_supportFinset, tc.card_supportFinset])
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < t.supportFinset.card by rw [tc.card_supportFinset]; decide)
      have e := orient hv (eq.trans (tc.supportFinset_eq_iff_mem_supportFinset.mpr hp))
      rw [← tc.eq_swap_mul_swap_iff_mem_supportFinset.mpr hp] at e
      rcases e with rfl | rfl
      · exact subset_closure ht
      · exact G.inv_mem (subset_closure ht)
    let F := Finset.univ.filter fun S : Finset α => Full G S ∧ 3 ≤ S.card
    have mem (S) : S ∈ F ↔ Full G S ∧ 3 ≤ S.card := by simp [F]
    obtain ⟨S,hS,maxS⟩ := F.exists_max_image Finset.card
      ⟨_, (mem _).mpr ⟨seed, tc.card_supportFinset.ge⟩⟩
    exact ⟨S, ((mem S).mp hS).1, ((mem S).mp hS).2, fun R f n => maxS R ((mem R).mpr ⟨f,n⟩)⟩
  obtain ⟨S,full,size,maxS⟩ := largest
  -- leave-the-set
  have leave (z : α) (hz : z ∉ S) :
      ∃ t ∈ T, ∃ a ∈ S, t a ≠ a ∧ ∃ x ∉ S, t x ≠ x := by
    by_contra! no
    have stable : ∀ g ∈ closure T, ∀ p, g p ∈ S ↔ p ∈ S := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem t ht =>
        by_cases moves : ∃ a ∈ S, t a ≠ a
        · obtain ⟨a,ha,ma⟩ := moves
          have fix := no t ht a ha ma
          intro p
          constructor
          · intro h; by_contra hp; exact hp (fix p hp ▸ h)
          · intro h; by_contra hp
            exact hp ((t.injective (fix (t p) hp)).symm ▸ h)
        · push Not at moves
          intro p
          exact ⟨fun h => t.injective (moves (t p) h) ▸ h, fun h => (moves p h).symm ▸ h⟩
      | one => exact fun _ => Iff.rfl
      | mul u v _ _ ihu ihv => exact fun p => (ihu (v p)).trans (ihv p)
      | inv u _ ihu => intro p; simpa using (ihu (u⁻¹ p)).symm
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨g,hg⟩ := htr.exists_smul_eq p z
    change (g : Perm α) p = z at hg
    exact hz (hg ▸ (stable g g.property p).mpr hp)
  -- two-points-inside (core)
  have grow {u : Perm α} {a b x : α} (hu : u ∈ G) (hc : u.IsThreeCycle)
      (ha : a ∈ S) (hb : b ∈ S) (hx : x ∉ S) (ab : a ≠ b)
      (hs : u.supportFinset = {a,b,x}) : Full G (insert x S) := by
    have tip : swap a b * swap b x ∈ G := by
      rcases orient hc hs with e | e
      · rwa [← e]
      · simpa [e] using G.inv_mem hu
    apply fixedPairOn (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) ab
    intro y hy ya yb
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact tip
    have d : [a,b,y].Nodup := by simp; grind
    apply full _ (triple d)
    rw [supportFinset_swap_mul_swap d]
    exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hy))
  -- one-point-inside
  have reduce {a x y : α} (ha : a ∈ S) (hx : x ∉ S) (hy : y ∉ S)
      (xy : x ≠ y) (ht : swap a x * swap x y ∈ G) :
      ∃ b ∈ S, a ≠ b ∧ swap a x * swap x b ∈ G := by
    obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp
      (show 1 < (S.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
    obtain ⟨ba,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨ca,hc⟩ := Finset.mem_erase.mp hc
    let g := swap a b * swap b c
    let t := swap a x * swap x y
    let s := g * t * g⁻¹
    have d : [a,b,c].Nodup := by simp; grind
    have hg : g ∈ G := by
      apply full _ (triple d)
      rw [supportFinset_swap_mul_swap d]
      exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
    have ga : g a = b := by simp [g, swap_apply_def, ba.symm, ca.symm]
    have gx : g x = x := by simp only [g, Perm.mul_apply, swap_apply_def]; grind
    have gy : g y = y := by simp only [g, Perm.mul_apply, swap_apply_def]; grind
    have es : s = swap b x * swap x y := by
      unfold s t
      rw [← mul_assoc, mul_swap_eq_swap_mul g a x, mul_assoc _ g (swap x y),
        mul_swap_eq_swap_mul g x y, ← mul_assoc, mul_inv_cancel_right, ga, gx, gy]
    have hs : s ∈ G := G.mul_mem (G.mul_mem hg ht) (G.inv_mem hg)
    have product : t * s⁻¹ = swap a x * swap x b := by
      rw [es, mul_inv_rev, swap_inv, swap_inv]
      ext p
      have ax : a ≠ x := by grind
      have ay : a ≠ y := by grind
      have bx : b ≠ x := by grind
      have by' : b ≠ y := by grind
      by_cases pa : p = a
      · subst p; simp [t, swap_apply_def, ax, ay, ba.symm]
      by_cases px : p = x
      · subst p; simp [t, swap_apply_def, bx, by', ba]
      by_cases pb : p = b
      · subst p; simp [t]
      by_cases py : p = y
      · subst p; simp [t, swap_apply_def, xy.symm, ay.symm, by'.symm]
      simp [t, swap_apply_def, pa, px, pb, py]
    exact ⟨b,hb,ba.symm, product ▸ (show t * s⁻¹ ∈ G from G.mul_mem ht (G.inv_mem hs))⟩
  -- everything
  have all (z : α) : z ∈ S := by
    by_contra hz
    obtain ⟨t,ht,a,ha,ma,w,hw,mw⟩ := leave z hz
    have tc := hT t ht
    have tm : t ∈ G := subset_closure ht
    have hs := tc.supportFinset_eq_iff_mem_supportFinset.mpr (mem_supportFinset_iff.mpr ma)
    have d := tc.nodup_iff_mem_supportFinset.mpr (mem_supportFinset_iff.mpr ma)
    simp at d
    have outside := mem_supportFinset_iff.mpr mw
    rw [hs] at outside
    simp only [Finset.mem_insert, Finset.mem_singleton] at outside
    have impossible {x : α} (hx : x ∉ S) (f : Full G (insert x S)) : False := by
      have n := Finset.card_insert_of_notMem hx
      have bound := maxS _ f (by omega)
      omega
    by_cases h₁ : t a ∈ S
    · have h₂ : t (t a) ∉ S := by grind
      exact impossible h₂ (grow tm tc ha h₁ h₂ ma.symm hs)
    by_cases h₂ : t (t a) ∈ S
    · exact impossible h₁ (grow tm tc ha h₂ h₁ (by grind) (by rw [hs]; ext; simp; tauto))
    rw [tc.eq_swap_mul_swap_iff_mem_supportFinset.mpr (mem_supportFinset_iff.mpr ma)] at tm
    obtain ⟨b,hb,ab,hm⟩ := reduce ha h₁ h₂ (by grind) tm
    have nd : [a,t a,b].Nodup := by simp; grind
    exact impossible h₁ (grow hm (triple nd) ha hb h₁ ab
      (by rw [supportFinset_swap_mul_swap nd]; ext; simp; tauto))
  apply le_antisymm inside
  rw [← closure_three_cycles_eq_alternating, closure_le]
  exact fun g hg => full g hg (fun p _ => all p)

end Arche.Lessons.Permutations.TransitiveThreeCycles
