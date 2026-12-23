import Arche.Lessons.SimplicialCohomology.Carriers

/-! A complex and its barycentric subdivision have the same homology and cohomology. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Subdivision
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Carriers

section cones
variable {R : Type} [CommRing R] {V W : Type} [Finite V] [DecidableEq V] [Finite W] [DecidableEq W]

/-- If `A σ` is a cone in `L` for each simplex `σ` of `K`, the chains of `A σ` are acyclic pieces
of the chains of `L`: putting the apex in front of a cycle gives a chain with this boundary. -/
def conePieces (R : Type) [CommRing R] (K : Complex V) (L : Complex W) (A : Finset V → Complex W)
    (le : ∀ σ ∈ K.faces, σ.Nonempty → (A σ).faces ⊆ L.faces)
    (mono : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, σ.Nonempty → σ ⊆ τ → (A σ).faces ⊆ (A τ).faces)
    (apex : ∀ σ ∈ K.faces, σ.Nonempty → ∃ a, ∀ s ∈ (A σ).faces, insert a s ∈ (A σ).faces) :
    Pieces K (chains R L) := by
  have fill : ∀ σ ∈ K.faces, σ.Nonempty → ∀ k, ∀ x ∈ C R (A σ) k, d R x = 0 →
      ∃ y ∈ C R (A σ) (k+1), d R y = x := by
    intro σ hσ ne k x hx hd
    obtain ⟨a, ha⟩ := apex σ hσ ne
    exact ⟨_, join_mem R a (fun s hs _ => ha s hs) hx, by rw [d_join, hd, mul_zero, sub_zero]⟩
  exact
  { ε := (ep R).comp (C R L 1).subtype
    aug := ep_bd
    P := fun σ n => (C R (A σ) (n+1)).comap (C R L (n+1)).subtype
    sub := fun σ _ _ n x hx => by
      change ((chains R L).bd n x).val ∈ C R (A σ) (n+1)
      rw [bd_val]; exact d_mem R hx
    mono := fun σ h τ g ne hs n x hx => C_mono (mono σ h τ g ne hs) _ hx
    onto := fun σ h ne r => by
      obtain ⟨a, ha⟩ := apex σ h ne
      have m : vtx R a ∈ C R (A σ) 1 := by
        rw [← word_one]
        exact gen R (l := [a]) (by simpa using ha _ (A σ).empty)
      refine ⟨⟨r • vtx R a, C_mono (le σ h ne) _ (Submodule.smul_mem _ r m)⟩,
        Submodule.smul_mem _ r m, ?_⟩
      change ep R (r • vtx R a) = r
      simp
    low := fun σ h ne x hx e => by
      obtain ⟨y, hy, g⟩ := fill σ h ne 1 x.val hx (by
        rw [d_low, show ep R x.val = 0 from e, zero_smul])
      exact ⟨⟨y, C_mono (le σ h ne) _ hy⟩, hy, Subtype.ext ((bd_val _ _).trans g)⟩
    high := fun σ h ne n x hx e => by
      obtain ⟨y, hy, g⟩ := fill σ h ne _ x.val hx (by rw [← bd_val, e]; rfl)
      exact ⟨⟨y, C_mono (le σ h ne) _ hy⟩, hy, Subtype.ext ((bd_val _ _).trans g)⟩ }
end cones

section subdivision
variable {V : Type} [Finite V] [LinearOrder V]

/-- The simplices of `K`. They are the vertices of the subdivision. -/
abbrev Simp (K : Complex V) := {s : Finset V // s ∈ K.faces ∧ s.Nonempty}

/-- The barycentric subdivision `K'`. Its simplices are the sets of simplices of `K` of which any
two are comparable. -/
def bary (K : Complex V) : Complex (Simp K) where
  faces := {t | ∀ a ∈ t, ∀ b ∈ t, a.val ⊆ b.val ∨ b.val ⊆ a.val}
  empty := by simp
  down := fun h g a ha b hb => h a (g ha) b (g hb)

/-- The last vertex of a simplex. -/
def last (K : Complex V) (s : Simp K) : V := s.val.max' s.property.2

/-- The subdivision of the complex of the faces of `σ`, as a part of `K'`. -/
def inside (K : Complex V) (σ : Finset V) : Complex (Simp K) where
  faces := {t | t ∈ (bary K).faces ∧ ∀ a ∈ t, a.val ⊆ σ}
  empty := ⟨(bary K).empty, by simp⟩
  down := fun h g => ⟨(bary K).down h.1 g, fun a ha => h.2 a (g ha)⟩

variable {K : Complex V}

/-- The union of the members of `t`. For a simplex `t` of `K'` it is the largest member. -/
def large (t : Finset (Simp K)) : Finset V := t.biUnion Subtype.val

lemma le_large {t : Finset (Simp K)} {a : Simp K} (h : a ∈ t) : a.val ⊆ large t :=
  Finset.subset_biUnion_of_mem Subtype.val h

lemma large_mem {t : Finset (Simp K)} (ht : t ∈ (bary K).faces) (ne : t.Nonempty) :
    ∃ m ∈ t, m.val = large t := by
  obtain ⟨m, hm, g⟩ := t.exists_max_image (fun a => a.val.card) ne
  refine ⟨m, hm, Finset.Subset.antisymm (le_large hm) (Finset.biUnion_subset.mpr fun a ha => ?_)⟩
  rcases ht a ha m hm with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (g a ha)).ge

lemma last_mem (a : Simp K) : last K a ∈ a.val := Finset.max'_mem _ _

/-- `λ` is a simplicial map. -/
lemma last_map : IsMap (bary K) K (last K) := by
  intro t ht
  rcases t.eq_empty_or_nonempty with rfl | ne
  · simpa using K.empty
  · obtain ⟨m, _, e⟩ := large_mem ht ne
    refine K.down m.property.1 (Finset.image_subset_iff.mpr fun a ha => ?_)
    rw [e]; exact le_large ha (last_mem a)

variable (R : Type) [CommRing R]

/-- Step 1. The cutting map: a vertex `v` goes to `[{v}]`, and an oriented simplex `s` on `σ` to
`σ * S(∂s)`. -/
def cut (K : Complex V) : ∀ n, (chains R K).X n →ₗ[R] E R (Simp K)
  | 0 => (someBasis R K 0).choose.constr R fun s =>
      vtx R ⟨s.val, s.property.1, Finset.card_pos.mp (by rw [s.property.2]; exact Nat.one_pos)⟩
  | n+1 => (someBasis R K (n+1)).choose.constr R fun s =>
      vtx R ⟨s.val, s.property.1, Finset.card_pos.mp (by rw [s.property.2]; exact Nat.succ_pos _)⟩ *
        cut K n ((chains R K).bd n ((someBasis R K (n+1)).choose s))

variable {R}
lemma cut_vertex (v : V) (hv : [v].toFinset ∈ K.faces) :
    cut R K 0 (sx R [v] rfl hv) = vtx R ⟨[v].toFinset, hv, by simp⟩ := by
  have hb := (someBasis R K 0).choose_spec
  let s : {s : Finset V // s ∈ K.faces ∧ s.card = 0+1} := ⟨[v].toFinset, hv, by simp⟩
  have e : sx R [v] rfl hv = (someBasis R K 0).choose s := by
    rw [hb]; apply Subtype.ext
    change word R [v] = word R ([v].toFinset).toList
    simp
  rw [e, cut, Module.Basis.constr_basis]

lemma cut_simplex {n : ℕ} (l : List V) (hl : l.length = n+2) (hK : l.toFinset ∈ K.faces)
    (hn : l.Nodup) : cut R K (n+1) (sx R l hl hK) =
      vtx R ⟨l.toFinset, hK, ne hl⟩ * cut R K n ((chains R K).bd n (sx R l hl hK)) := by
  have hb := (someBasis R K (n+1)).choose_spec
  let s : {s : Finset V // s ∈ K.faces ∧ s.card = n+1+1} :=
    ⟨l.toFinset, hK, (List.toFinset_card_of_nodup hn).trans hl⟩
  have key : cut R K (n+1) ((someBasis R K (n+1)).choose s) = vtx R ⟨l.toFinset, hK, ne hl⟩ *
      cut R K n ((chains R K).bd n ((someBasis R K (n+1)).choose s)) := by
    rw [cut, Module.Basis.constr_basis]
  have perm : l.Perm s.val.toList :=
    (List.perm_ext_iff_of_nodup hn s.val.nodup_toList).mpr (by simp [s])
  rw [hb] at key
  rcases sx_perm (R := R) perm hl hK (by simpa using s.property.2)
    (by simpa using s.property.1) with w | w
  · rw [w, key]
  · rw [w, map_neg, map_neg, map_neg, key, mul_neg]

/-- The value on a simplex on `σ` is a chain of the subdivision of `⟨σ⟩`. -/
lemma cut_inside : ∀ (n : ℕ) (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces),
    l.Nodup → cut R K n (sx R l hl hK) ∈ C R (inside K l.toFinset) (n+1)
  | 0, l, hl, hK, _ => by
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    rw [cut_vertex, ← word_one]
    exact gen R (l := [_]) ⟨by simp [bary], by simp⟩
  | n+1, l, hl, hK, hn => by
    rw [cut_simplex l hl hK hn]
    refine join_mem R (K := inside K l.toFinset) (L := inside K l.toFinset) _ (fun t ht _ => ⟨?_, ?_⟩) ?_
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact .inl (Finset.Subset.refl _)
        · exact .inr (ht.2 b hb)
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact .inl (ht.2 a ha)
        · exact ht.1 a ha b hb
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.Subset.refl _
      · exact ht.2 a ha
    · refine mem_of_simplex hK _ _ (fun u hu hu' un us => ?_) _ (bd_simplex l hl hK)
      exact C_mono (K := inside K u.toFinset) (L := inside K l.toFinset)
        (fun t ht => ⟨ht.1, fun a ha => (ht.2 a ha).trans us⟩) _ (cut_inside n u hu hu' un)

lemma cut_low (x : (chains R K).X 0) : d R (cut R K 0 x) = ep R x.val • 1 := by
  refine LinearMap.congr_fun (f := (d R).comp (cut R K 0))
    (g := ((ep R).comp (C R K 1).subtype).smulRight 1) (C_ext fun l hl hK _ => ?_) x
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  change d R (cut R K 0 (sx R [v] _ hK)) = ep R (word R [v]) • 1
  rw [cut_vertex, d_vtx, word_one, ep_vtx, one_smul]

/-- `∂S = S∂`, by the formula for the boundary of `σ * c`. -/
lemma cut_chain : ∀ (n : ℕ) (x : (chains R K).X (n+1)),
    d R (cut R K (n+1) x) = cut R K n ((chains R K).bd n x) := by
  intro n x
  refine LinearMap.congr_fun (f := (d R).comp (cut R K (n+1)))
    (g := (cut R K n).comp ((chains R K).bd n)) (C_ext fun l hl hK hn => ?_) x
  change d R (cut R K (n+1) _) = cut R K n ((chains R K).bd n _)
  rw [cut_simplex l hl hK hn, d_join]
  have zero : d R (cut R K n ((chains R K).bd n (sx R l hl hK))) = 0 := by
    cases n with
    | zero => rw [cut_low, ep_bd, zero_smul]
    | succ n => rw [cut_chain n, (chains R K).sq, map_zero]
  rw [zero, mul_zero, sub_zero]

/-- Step 1. The chain map `S : C_*(K) → C_*(K')`. -/
def S (R : Type) [CommRing R] (K : Complex V) : Cx.Hom (chains R K) (chains R (bary K)) where
  f n := (cut R K n).codRestrict _ fun x => by
    refine C_induction (p := fun x => cut R K n x ∈ C R (bary K) (n+1)) ?_ ?_ ?_ ?_ x
    · exact fun l hl hK hn => C_mono (K := inside K l.toFinset) (L := bary K) (fun _ h => h.1) _
        (cut_inside n l hl hK hn)
    · simp
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
  comm n x := Subtype.ext ((bd_val _ _).trans (cut_chain n x))

lemma S_val (n : ℕ) (x : (chains R K).X n) : ((S R K).f n x).val = cut R K n x := rfl

/-- Step 2, first case. The pieces are the simplices of `K` with their faces. -/
lemma onK : ∃ Q : Pieces K (chains R K),
    (∀ n, Carried Q (((pushHom last_map).comp (S R K)).f n)) ∧
    (∀ n, Carried Q (Cx.Hom.one.f n)) ∧ Unital Q ((pushHom last_map).comp (S R K)) ∧
    Unital Q Cx.Hom.one := by
  refine ⟨conePieces R K K simplex (fun σ h _ _ ht => K.down h ht)
    (fun _ _ _ _ _ h _ ht => Finset.Subset.trans ht h)
    (fun σ _ ⟨a, ha⟩ => ⟨a, fun s hs => Finset.insert_subset ha hs⟩), ?_, ?_, ?_, ?_⟩
  · intro n l hl hK hn
    refine Boundary.preserves R (K := inside K l.toFinset) (fun t ht => ?_)
      (cut_inside n l hl hK hn)
    exact Finset.image_subset_iff.mpr fun a ha => ht.2 a ha (last_mem a)
  · intro n l hl hK _
    change word R l ∈ C R (simplex l.toFinset) (n+1)
    rw [← hl]; exact gen R (Finset.Subset.refl _)
  · intro v hv
    change ep R (push R (last K) (cut R K 0 _)) = 1
    rw [cut_vertex, ← word_one, Boundary.onWord, List.map_singleton, word_one, ep_vtx]
  · intro v hv
    change ep R (word R [v]) = 1
    rw [word_one, ep_vtx]

/-- Step 2, second case. The piece of a simplex `σ_0 ⊂ ⋯ ⊂ σ_k` of `K'` is the subdivision of
`⟨σ_k⟩`, a cone with the apex `σ_k`. -/
lemma onBary : ∃ Q : Pieces (bary K) (chains R (bary K)),
    (∀ n, Carried Q (((S R K).comp (pushHom last_map)).f n)) ∧
    (∀ n, Carried Q (Cx.Hom.one.f n)) ∧ Unital Q ((S R K).comp (pushHom last_map)) ∧
    Unital Q Cx.Hom.one := by
  refine ⟨conePieces R (bary K) (bary K) (fun t => inside K (large t)) (fun _ _ _ _ h => h.1)
    (fun s _ t _ _ h u hu => ⟨hu.1, fun a ha => (hu.2 a ha).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ h)⟩) ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht ne
    obtain ⟨m, _, e⟩ := large_mem ht ne
    refine ⟨m, fun s hs => ⟨?_, ?_⟩⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with ha' | ha'
      · rcases Finset.mem_insert.mp hb with hb' | hb'
        · exact .inl (by rw [ha', hb'])
        · exact .inr (by rw [ha', e]; exact hs.2 b hb')
      · rcases Finset.mem_insert.mp hb with hb' | hb'
        · exact .inl (by rw [hb', e]; exact hs.2 a ha')
        · exact hs.1 a ha' b hb'
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact e.le
      · exact hs.2 a ha
  · intro n l hl hK hn
    obtain ⟨m, _, e⟩ := large_mem hK (ne hl)
    have hσ : large l.toFinset ∈ K.faces := e ▸ m.property.1
    change cut R K n ((pushHom last_map).f n (sx R l hl hK)) ∈ C R (inside K (large l.toFinset)) _
    refine mem_of_simplex hσ _ _ (fun u hu hu' un us => ?_) _ ?_
    · exact C_mono (K := inside K u.toFinset) (L := inside K (large l.toFinset))
        (fun t ht => ⟨ht.1, fun a ha => (ht.2 a ha).trans us⟩) _ (cut_inside n u hu hu' un)
    · rw [push_val, sx_val, Boundary.onWord, ← hl, ← List.length_map (f := last K)]
      refine gen R (fun v hv => ?_)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact le_large (List.mem_toFinset.mpr ha) (last_mem a)
  · intro n l hl hK _
    change word R l ∈ C R (inside K (large l.toFinset)) (n+1)
    rw [← hl]; exact gen R ⟨hK, fun a ha => le_large ha⟩
  · intro v hv
    have e : (pushHom last_map).f 0 (sx R [v] rfl hv) = sx R [last K v] rfl
        (by simpa using K.down v.property.1 (Finset.singleton_subset_iff.mpr (last_mem v))) :=
      Subtype.ext (Boundary.onWord R (last K) [v])
    change ep R (cut R K 0 ((pushHom last_map).f 0 _)) = 1
    rw [e, cut_vertex, ep_vtx]
  · intro v hv
    change ep R (word R [v]) = 1
    rw [word_one, ep_vtx]

/-- top.cohomology.subdivision.proof. The last vertex map `λ : K' → K` is simplicial, and it
induces isomorphisms on homology and on cohomology in all degrees, with all coefficients. -/
theorem subdivision (K : Complex V) :
    ∃ h : IsMap (bary K) K (last K), ∀ (R : Type) [CommRing R] (n : ℕ),
      Function.Bijective (Boundary.induced R h false (n+1)) ∧
      Function.Bijective ((pushHom (R := R) h).onHC n) := by
  refine ⟨last_map, fun R _ n => ?_⟩
  obtain ⟨Q, a, b, u, v⟩ := onK (R := R) (K := K)
  obtain ⟨Q', a', b', u', v'⟩ := onBary (R := R) (K := K)
  obtain ⟨h, _⟩ := homotopy Q _ _ a b u v
  obtain ⟨h', _⟩ := homotopy Q' _ _ a' b' u' v'
  have r1 : ∀ x, (pushHom last_map).onH n ((S R K).onH n x) = x := fun x => by
    rw [← Cx.Hom.onH_comp, sameH h, Cx.Hom.onH_one]
  have r2 : ∀ x, (S R K).onH n ((pushHom last_map).onH n x) = x := fun x => by
    rw [← Cx.Hom.onH_comp, sameH h', Cx.Hom.onH_one]
  have r3 : ∀ x, (S R K).onHC n ((pushHom last_map).onHC n x) = x := fun x => by
    rw [← Cx.Hom.onHC_comp, sameHC h, Cx.Hom.onHC_one]
  have r4 : ∀ x, (pushHom last_map).onHC n ((S R K).onHC n x) = x := fun x => by
    rw [← Cx.Hom.onHC_comp, sameHC h', Cx.Hom.onHC_one]
  constructor
  · have g : Function.Bijective ((pushHom (R := R) (last_map (K := K))).onH n) :=
      Function.bijective_iff_has_inverse.mpr ⟨_, r2, r1⟩
    have e : (Boundary.induced R (last_map (K := K)) false (n+1) : _ → _) =
        (bridge R K n).symm ∘ (pushHom last_map).onH n ∘ bridge R (bary K) n := by
      funext x
      exact ((LinearEquiv.symm_apply_eq _).mpr (bridge_induced last_map n x).symm).symm
    rw [e]
    exact (bridge R K n).symm.bijective.comp (g.comp (bridge R (bary K) n).bijective)
  · exact Function.bijective_iff_has_inverse.mpr ⟨_, r3, r4⟩
end subdivision
end Arche.Lessons.SimplicialCohomology.Subdivision
