import Arche.Lessons.GraphMinors.Cycles

open Equiv Equiv.Perm Relation
namespace Arche.Lessons.GraphMinors.Surgery
variable {D : Type*} [Finite D] {σ α : Perm D}

section swap
variable [DecidableEq D] {a b : D}

/-- Step 1: `a` and `b` are in different components, or in one face and at different vertices. -/
lemma flat_join (h : FlatPair σ α)
    (c : ¬ SameComp σ α a b ∨ ((σ * α).SameCycle a b ∧ ¬ σ.SameCycle a b)) :
    FlatPair (swap a b * σ) α := by
  obtain ⟨sq, free, e⟩ := h
  refine ⟨sq, free, ?_⟩
  rw [mul_assoc]
  rcases c with c | ⟨c, c'⟩
  · have v := swap_join (p := σ) fun h => c (.of_cycle h)
    have f := swap_join (p := σ * α) fun h => c (.of_face h)
    have k := SameComp.comps_join (α := α) c (.of_cycle v.1)
    have := v.2.1; have := f.2.1
    omega
  · have ne : a ≠ b := fun h => c' (h ▸ SameCycle.refl _ _)
    have v := swap_join c'
    have f := swap_split ne c
    have k := SameComp.comps_same (α := α) (.of_face c) (.of_cycle v.1)
    have := v.2.1; have := f.2
    omega

/-- Step 2: `a` and `b` are at one vertex and in one face. -/
lemma flat_split (h : FlatPair σ α) (ne : a ≠ b) (cv : σ.SameCycle a b)
    (cf : (σ * α).SameCycle a b) :
    FlatPair (swap a b * σ) α ∧ comps (swap a b * σ) α = comps σ α + 1 ∧
      ¬ SameComp (swap a b * σ) α a b := by
  obtain ⟨sq, free, e⟩ := h
  have v := swap_split ne cv
  have f := swap_split ne cf
  have le := euler_le (σ := swap a b * σ) sq free
  rw [mul_assoc] at le
  have := v.2; have := f.2
  -- only the component of `a` and `b` can have been divided, into two parts
  have n : ¬ SameComp (swap a b * σ) α a b := fun h => by
    have := SameComp.comps_same (α := α) (.of_cycle cv) h
    omega
  have k := SameComp.comps_join (σ := swap a b * σ) (α := α) (a := a) (b := b) n
    (by rw [SameComp.swap_swap]; exact .of_cycle cv)
  rw [SameComp.swap_swap] at k
  refine ⟨⟨sq, free, ?_⟩, k.symm, n⟩
  rw [mul_assoc]; omega

/-- For step 4: one dart is taken away from its vertex, where it is followed by `σ d`. If `d` and
`σ d` are in different faces, these are joined, and the component is not divided: a face that passes
between two parts would contain both darts. -/
lemma flat_detach (h : FlatPair σ α) (d : D) : FlatPair (swap d (σ d) * σ) α := by
  by_cases f : σ d = d
  · rw [f, swap_self]; exact h
  have cv : σ.SameCycle d (σ d) := (SameCycle.refl _ _).apply_right
  by_cases cf : (σ * α).SameCycle d (σ d)
  · exact (flat_split h (Ne.symm f) cv cf).1
  obtain ⟨sq, free, e⟩ := h
  have v := swap_split (Ne.symm f) cv
  have g := swap_join cf
  have one : SameComp (swap d (σ d) * σ) α d (σ d) := .of_face (by rw [mul_assoc]; exact g.1)
  have k := SameComp.comps_same (α := α) (.of_cycle cv) one
  refine ⟨sq, free, ?_⟩
  rw [mul_assoc]
  have := v.2; have := g.2.1
  omega
end swap

/-! ### Restriction to a union of components -/

lemma card_restrict (s : Setoid D) (p : D → Prop) (h : ∀ x y, s x y → (p x ↔ p y)) :
    Nat.card (Quotient s) = Nat.card (Quotient (s.comap (Subtype.val : {x // p x} → D))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x // ¬ p x} → D))) := by
  let c : D → Quotient s := Quotient.mk s
  have hc : ∀ x y, s x y ↔ c x = c y := fun x y => Quotient.eq.symm
  rw [card_classes s c hc, card_classes (s.comap _) (c ∘ Subtype.val) fun x y => hc x y,
    card_classes (s.comap _) (c ∘ Subtype.val) fun x y => hc x y, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq _ (Set.toFinite _)
      (Set.toFinite _)]
  · congr 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      by_cases q : p x
      exacts [Or.inl ⟨⟨x, q⟩, rfl⟩, Or.inr ⟨⟨x, q⟩, rfl⟩]
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact ⟨x, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact y.2 ((h _ _ ((hc _ _).2 e)).2 x.2)

section restrict
variable {p : D → Prop}

omit [Finite D] in
lemma keep_cycle {τ : Perm D} (h : ∀ x, p (τ x) ↔ p x) {x y : D} (c : τ.SameCycle x y) :
    p x ↔ p y := by
  exact SameComp.lift (α := τ) (r := fun x y => p x ↔ p y) ⟨fun _ => .rfl, .symm, .trans⟩
    (fun x => (h x).symm) (fun x => (h x).symm) (.of_cycle c)

lemma cyc_restrict (τ : Perm D) (h : ∀ x, p (τ x) ↔ p x) :
    cyc τ = cyc (τ.subtypePerm h) + cyc (τ.subtypePerm (p := fun x => ¬ p x) fun x => (h x).not) := by
  rw [cyc, card_restrict _ p fun x y c => keep_cycle h c]
  congr 1
  · exact card_congr_classes (Equiv.refl _) fun x y => sameCycle_subtypePerm.symm
  · exact card_congr_classes (Equiv.refl _) fun x y => sameCycle_subtypePerm.symm

omit [Finite D] in
lemma comp_restrict (hs : ∀ x, p (σ x) ↔ p x) (ha : ∀ x, p (α x) ↔ p x) (x y : {x // p x}) :
    SameComp σ α x y ↔ SameComp (σ.subtypePerm hs) (α.subtypePerm ha) x y := by
  constructor
  · intro h
    let r : D → D → Prop := fun x y => (p x ↔ p y) ∧ ∀ hx hy,
      SameComp (σ.subtypePerm hs) (α.subtypePerm ha) ⟨x, hx⟩ ⟨y, hy⟩
    have e : Equivalence r := ⟨fun x => ⟨Iff.rfl, fun _ _ => .refl _⟩,
      fun h => ⟨h.1.symm, fun hx hy => (h.2 hy hx).symm⟩,
      fun h k => ⟨h.1.trans k.1, fun hx hy => (h.2 hx (h.1.1 hx)).trans (k.2 _ hy)⟩⟩
    exact (SameComp.lift e (fun x => ⟨(hs x).symm, fun hx _ => .left (⟨x, hx⟩ : {x // p x})⟩)
      (fun x => ⟨(ha x).symm, fun hx _ => .right (⟨x, hx⟩ : {x // p x})⟩) h).2 x.2 y.2
  · intro h
    exact SameComp.lift (r := fun x y : {x // p x} => SameComp σ α x y)
      ⟨fun _ => .refl _, .symm, .trans⟩ (fun x => .left x.1) (fun x => .right x.1) h

lemma comps_restrict (hs : ∀ x, p (σ x) ↔ p x) (ha : ∀ x, p (α x) ↔ p x) :
    comps σ α = comps (σ.subtypePerm hs) (α.subtypePerm ha) +
      comps (σ.subtypePerm (p := fun x => ¬ p x) fun x => (hs x).not)
        (α.subtypePerm (p := fun x => ¬ p x) fun x => (ha x).not) := by
  rw [comps_eq, card_restrict _ p, comps_eq, comps_eq]
  · congr 1
    · exact card_congr_classes (Equiv.refl _) fun x y => comp_restrict hs ha x y
    · exact card_congr_classes (Equiv.refl _) fun x y =>
        comp_restrict (p := fun x => ¬ p x) (fun x => (hs x).not) (fun x => (ha x).not) x y
  · intro x y h
    exact SameComp.lift (r := fun x y => p x ↔ p y) ⟨fun _ => .rfl, .symm, .trans⟩
      (fun x => (hs x).symm) (fun x => (ha x).symm) h
end restrict

/-! ### The removal of an edge -/

variable (σ α) in
open Classical in
/-- `d` and `α d` are taken out of the cycles of `σ`. They become cycles of their own. -/
noncomputable def cut2 (d : D) : Perm D :=
  swap (α d) ((swap d (σ d) * σ) (α d)) * (swap d (σ d) * σ)

/-- The darts that remain. -/
abbrev Rest (α : Perm D) (d : D) := {x // x ≠ d ∧ x ≠ α d}

omit [Finite D] in
lemma cut2_fix (d : D) : cut2 σ α d d = d ∧ cut2 σ α d (α d) = α d := by
  classical
  have f : (swap d (σ d) * σ) d = d := by simp
  constructor
  · by_cases q : α d = d
    · simp [cut2, q]
    · rw [cut2, Perm.mul_apply, f, swap_apply_of_ne_of_ne (Ne.symm q)]
      intro h
      exact q ((swap d (σ d) * σ).injective (h.symm.trans f.symm))
  · simp [cut2]

omit [Finite D] in
lemma cut2_mem (d x : D) : (cut2 σ α d x ≠ d ∧ cut2 σ α d x ≠ α d) ↔ (x ≠ d ∧ x ≠ α d) := by
  have f := cut2_fix (σ := σ) (α := α) d
  have g := (cut2 σ α d).injective
  constructor
  · rintro ⟨h, k⟩
    exact ⟨fun q => h (q ▸ f.1), fun q => k (by rw [q]; exact f.2)⟩
  · rintro ⟨h, k⟩
    exact ⟨fun q => h (g (q.trans f.1.symm)), fun q => k (g (q.trans f.2.symm))⟩

omit [Finite D] in
lemma rest_mem (sq : α * α = 1) (d x : D) : (α x ≠ d ∧ α x ≠ α d) ↔ (x ≠ d ∧ x ≠ α d) := by
  have i : ∀ x, α (α x) = x := fun x => by rw [← Perm.mul_apply, sq]; rfl
  constructor
  · rintro ⟨h, k⟩
    exact ⟨fun q => k (q ▸ rfl), fun q => h (by rw [q, i])⟩
  · rintro ⟨h, k⟩
    exact ⟨fun q => k (by rw [← q, i]), fun q => h (α.injective q)⟩

/-- The permutation of the remaining darts whose cycles are the reduced vertices. -/
noncomputable def cut (σ α : Perm D) (d : D) : Perm (Rest α d) := (cut2 σ α d).subtypePerm (cut2_mem d)

/-- The exchange of the two directions of the remaining edges. -/
def rest (sq : α * α = 1) (d : D) : Perm (Rest α d) := α.subtypePerm (rest_mem sq d)

/-- The list `l` of remaining darts is a face after the removal. -/
def NewFace (σ : Perm D) (sq : α * α = 1) (d : D) (l : List D) : Prop :=
  ∃ l' : List (Rest α d), l'.map Subtype.val = l ∧ Cyc (cut σ α d * rest sq d) l'

omit [Finite D] in
lemma newFace_iff (sq : α * α = 1) {d : D} {l : List D} (hd : d ∉ l) (hd' : α d ∉ l) :
    NewFace σ sq d l ↔ Cyc (cut2 σ α d * α) l := by
  have c : ∀ l' : List (Rest α d), Cyc (cut2 σ α d * α) (l'.map Subtype.val) ↔
      Cyc (cut σ α d * rest sq d) l' := fun l' => Cyc.map Subtype.val_injective fun x => rfl
  constructor
  · rintro ⟨l', rfl, h⟩; exact (c l').2 h
  · intro h
    refine ⟨l.pmap Subtype.mk fun x hx => ⟨fun q => hd (q ▸ hx), fun q => hd' (q ▸ hx)⟩, ?_, ?_⟩
    · simp [List.map_pmap]
    · rw [← c]; simpa [List.map_pmap] using h

/-- Step 3, faces. If `d` and `α d` are in one face, it falls into the part `P` between `d` and
`α d` and the part `Q` between `α d` and `d`. If they are in different faces, these are joined and
lose `d` and `α d`. Empty parts are left out. The other faces stay. -/
lemma faces_cut (sq : α * α = 1) (free : ∀ d, α d ≠ d) (d : D) :
    ((∃ P Q, Cyc (σ * α) (d :: P ++ α d :: Q) ∧ (P = [] ∨ NewFace σ sq d P) ∧
        (Q = [] ∨ NewFace σ sq d Q)) ∨
      (∃ P Q, ¬ (σ * α).SameCycle d (α d) ∧ Cyc (σ * α) (d :: P) ∧ Cyc (σ * α) (α d :: Q) ∧
        (P ++ Q = [] ∨ NewFace σ sq d (P ++ Q)))) ∧
    ∀ l, Cyc (σ * α) l → d ∉ l → α d ∉ l → NewFace σ sq d l := by
  classical
  have i : ∀ x, α (α x) = x := fun x => by rw [← Perm.mul_apply, sq]; rfl
  set φ := σ * α with hφ
  -- the faces after `d` has been taken away, and then `α d`
  let ψ : Perm D := swap d (φ (α d)) * φ
  have e1 : (swap d (σ d) * σ) * α = ψ := by
    simp only [ψ, hφ, mul_assoc, Perm.mul_apply, i]
  have e2 : cut2 σ α d * α = swap (α d) (ψ d) * ψ := by
    rw [← e1, cut2, mul_assoc]; rfl
  have second : ∀ R, Cyc ψ (d :: (R ++ [α d])) → R = [] ∨ NewFace σ sq d R := by
    intro R h
    rcases R with _ | ⟨r, R⟩
    · exact Or.inl rfl
    right
    have n := h.nodup
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false, not_or] at n
    rw [newFace_iff sq (by simp; tauto) (by
      intro m
      rcases List.mem_cons.1 m with m | m
      · exact n.2.1.2 m.symm
      · exact n.2.2.2.2 _ m _ rfl rfl), e2]
    have q : ψ d = r := h.next
    rw [q]
    have h' : Cyc ψ ((d :: r :: R) ++ α d :: []) := by simpa using h
    have h'' : Cyc ψ (α d :: [d] ++ r :: R) := by simpa using h'.rot
    exact h''.split.2
  have third : ∀ l, Cyc ψ l → d ∉ l → α d ∉ l → NewFace σ sq d l := by
    intro l h h1 h2
    rw [newFace_iff sq h1 h2, e2]
    refine h.keep h2 fun h3 => h1 ?_
    exact (h.mem_iff h3).2 (SameCycle.refl _ _).apply_left
  refine ⟨?_, fun l h h1 h2 => third l (h.keep h1 fun h3 => h2 ?_) h1 h2⟩
  swap
  · exact (h.mem_iff h3).2 (SameCycle.refl _ _).apply_left
  obtain ⟨A, hA⟩ := Cyc.exists_cons φ d
  by_cases mem : α d ∈ A
  · -- one face
    left
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem mem
    have h : Cyc φ (d :: P ++ α d :: Q) := hA
    have nd := List.nodup_append.1 h.nodup
    refine ⟨P, Q, h, ?_⟩
    rcases Q with _ | ⟨q, Q⟩
    · have e : φ (α d) = d := h.rot.next
      have : ψ = φ := by simp only [ψ, e, swap_self]; rfl
      exact ⟨second P (by rw [this]; simpa using h), Or.inl rfl⟩
    · have e : φ (α d) = q := h.rot.next
      have h' : Cyc φ (d :: (P ++ [α d]) ++ q :: Q) := by simpa using h
      subst e
      have s := h'.split
      refine ⟨second P s.1, Or.inr (third _ s.2 ?_ ?_)⟩
      · exact fun m => nd.2.2 d (by simp) d (List.mem_cons_of_mem _ m) rfl
      · exact (List.nodup_cons.1 nd.2.1).1
  · -- two faces
    right
    obtain ⟨Q, hQ⟩ := Cyc.exists_cons φ (α d)
    have nc : ¬ φ.SameCycle d (α d) := fun h => by
      have := (hA.mem_iff (List.mem_cons_self ..)).2 h
      rcases List.mem_cons.1 this with h | h
      exacts [free d h, mem h]
    refine ⟨A, Q, nc, hA, hQ, second _ ?_⟩
    have dis : (d :: A).Disjoint (α d :: Q) := fun x h1 h2 =>
      nc (((hA.mem_iff (List.mem_cons_self ..)).1 h1).trans
        ((hQ.mem_iff (List.mem_cons_self ..)).1 h2).symm)
    rcases Q with _ | ⟨q, Q⟩
    · have j := hA.join hQ dis
      have e : φ (α d) = α d := hQ.next_one
      simp only [ψ, e]; simpa using j
    · have r : Cyc φ (q :: Q ++ [α d]) := Cyc.rot (A := [α d]) hQ
      have j := hA.join r (fun x h1 h2 => dis h1 (by simp at h2 ⊢; tauto))
      have e : φ (α d) = q := hQ.next
      simp only [ψ, e]; simpa using j

omit [Finite D] in
/-- Step 3, vertices: after a remaining dart comes the next remaining dart of its cycle. -/
lemma next_cut (d : D) (x : Rest α d) :
    (cut σ α d x).1 = σ x ∨ ((σ x = d ∨ σ x = α d) ∧ ((cut σ α d x).1 = σ (σ x) ∨
      ((σ (σ x) = d ∨ σ (σ x) = α d) ∧ (cut σ α d x).1 = σ (σ (σ x))))) := by
  classical
  have m := (cut σ α d x).2
  have v : (cut σ α d x).1 = swap (α d) (swap d (σ d) (σ (α d))) (swap d (σ d) (σ x)) := rfl
  have nx : σ x ≠ σ d := fun h => x.2.1 (σ.injective h)
  have nx' : σ x ≠ σ (α d) := fun h => x.2.2 (σ.injective h)
  rw [v] at m ⊢
  by_cases h1 : σ x = d
  · have e : swap d (σ d) (σ x) = σ d := by rw [h1, swap_apply_left]
    rw [e] at m ⊢
    by_cases h2 : σ d = α d
    · rw [h2, swap_apply_left] at m ⊢
      have n1 : σ (α d) ≠ d := fun h => x.2.2 (σ.injective (h1.trans h.symm))
      have n2 : σ (α d) ≠ α d := fun h => by
        have : α d = d := σ.injective (h.trans h2.symm)
        rw [this] at m
        simp [this] at h2
        exact x.2.1 (σ.injective (h1.trans h2.symm))
      rw [swap_apply_of_ne_of_ne n1 n2]
      exact Or.inr ⟨Or.inl h1, Or.inr ⟨Or.inr (by rw [h1, h2]), by rw [h1, h2]⟩⟩
    · right; refine ⟨Or.inl h1, Or.inl ?_⟩
      rw [h1]
      by_cases h3 : σ d = swap d (σ d) (σ (α d))
      · have h4 : σ (α d) = d := by
          have := congrArg (swap d (σ d)) h3
          rw [swap_apply_right, swap_apply_self] at this; exact this.symm
        exact absurd (σ.injective (h1.trans h4.symm)) x.2.2
      · exact swap_apply_of_ne_of_ne h2 h3
  · have e : swap d (σ d) (σ x) = σ x := swap_apply_of_ne_of_ne h1 nx
    rw [e] at m ⊢
    by_cases h2 : σ x = α d
    · right; refine ⟨Or.inr h2, ?_⟩
      rw [h2, swap_apply_left]
      by_cases h3 : σ (α d) = d
      · right; rw [h3, swap_apply_left]; exact ⟨Or.inl rfl, rfl⟩
      · left
        refine swap_apply_of_ne_of_ne h3 fun h => h1 (h2.trans (σ.injective h))
    · left
      refine swap_apply_of_ne_of_ne h2 fun h => ?_
      have := congrArg (swap d (σ d)) h
      rw [e, swap_apply_self] at this
      exact nx' this

/-- Step 4: the remaining pair is flat, and its vertices are the reduced old ones. -/
lemma flat_cut (h : FlatPair σ α) (d : D) :
    FlatPair (cut σ α d) (rest h.1 d) ∧
      ∀ x y, (cut σ α d).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  classical
  have h2 : FlatPair (cut2 σ α d) α := flat_detach (flat_detach h d) (α d)
  constructor
  · obtain ⟨sq, free, e⟩ := h2
    have sq' : rest h.1 d * rest h.1 d = 1 := by
      ext x
      change α (α x.1) = x.1
      rw [← Perm.mul_apply, sq]; rfl
    have free' : ∀ x, rest h.1 d x ≠ x := fun x q => free x.1 (congrArg Subtype.val q)
    refine ⟨sq', free', ?_⟩
    have hs := cut2_mem (σ := σ) (α := α) d
    have ha := rest_mem h.1 d
    have hf : ∀ x, ((cut2 σ α d * α) x ≠ d ∧ (cut2 σ α d * α) x ≠ α d) ↔ (x ≠ d ∧ x ≠ α d) :=
      fun x => (hs (α x)).trans (ha x)
    have cs := cyc_restrict (p := fun x => x ≠ d ∧ x ≠ α d) _ hs
    have ca := cyc_restrict (p := fun x => x ≠ d ∧ x ≠ α d) _ ha
    have cf := cyc_restrict (p := fun x => x ≠ d ∧ x ≠ α d) _ hf
    have ck := comps_restrict (p := fun x => x ≠ d ∧ x ≠ α d) hs ha
    have le := euler_le (σ := cut σ α d) sq' free'
    -- the removed edge is a component with two vertices, one edge and one face
    let σ₀ := (cut2 σ α d).subtypePerm (p := fun x => ¬ (x ≠ d ∧ x ≠ α d)) fun x => (hs x).not
    let α₀ := α.subtypePerm (p := fun x => ¬ (x ≠ d ∧ x ≠ α d)) fun x => (ha x).not
    have one : σ₀ = 1 := by
      ext ⟨x, hx⟩
      change cut2 σ α d x = x
      have : x = d ∨ x = α d := by tauto
      rcases this with rfl | rfl
      exacts [(cut2_fix _).1, (cut2_fix _).2]
    have two : Nat.card {x // ¬ (x ≠ d ∧ x ≠ α d)} = 2 := by
      have : {x | ¬ (x ≠ d ∧ x ≠ α d)} = ({d, α d} : Set D) := by
        ext x; simp; tauto
      change Nat.card ({x | ¬ (x ≠ d ∧ x ≠ α d)} : Set D) = 2
      rw [this, Nat.card_coe_set_eq, Set.ncard_pair (h.2.1 d).symm]
    have sq0 : α₀ * α₀ = 1 := by
      ext x
      change α (α x.1) = x.1
      rw [← Perm.mul_apply, sq]; rfl
    have free0 : ∀ x, α₀ x ≠ x := fun x q => free x.1 (congrArg Subtype.val q)
    have ea := card_eq_two_cyc sq0 free0
    have le0 := euler_le (σ := σ₀) sq0 free0
    have cs0 : cyc σ₀ = 2 := by rw [one, cyc_one, two]
    have cf0 : cyc (σ₀ * α₀) = 1 := by rw [one, one_mul]; omega
    have f0 : (cut2 σ α d * α).subtypePerm (p := fun x => ¬ (x ≠ d ∧ x ≠ α d))
        (fun x => (hf x).not) = σ₀ * α₀ := rfl
    have f1 : (cut2 σ α d * α).subtypePerm hf = cut σ α d * rest h.1 d := rfl
    change cyc (cut2 σ α d) = cyc (cut σ α d) + cyc σ₀ at cs
    change cyc α = cyc (rest h.1 d) + cyc α₀ at ca
    rw [f0, f1] at cf
    change comps _ _ = comps (cut σ α d) (rest h.1 d) + comps σ₀ α₀ at ck
    omega
  · intro x y
    rw [cut, sameCycle_subtypePerm, cut2, same_detach x.2.2 y.2.2, same_detach x.2.1 y.2.1]

/-- comb.minors.surgery.proof. The three parts of the statement for a flat pair of permutations.
The number of components is `comps`, and a face is a cycle of `σ * α`, written as a list. -/
theorem surgery [DecidableEq D] (h : FlatPair σ α) :
    -- the faces of the new pair
    (∀ a b, swap a b * σ * α = swap a b * (σ * α)) ∧
    -- (a)
    (∀ a b, (¬ SameComp σ α a b ∨ ((σ * α).SameCycle a b ∧ ¬ σ.SameCycle a b)) →
      FlatPair (swap a b * σ) α ∧ ∀ x y, (swap a b * σ).SameCycle x y ↔ σ.SameCycle x y ∨
        (σ.SameCycle x a ∧ σ.SameCycle y b) ∨ (σ.SameCycle x b ∧ σ.SameCycle y a)) ∧
    -- (b)
    (∀ a b, a ≠ b → σ.SameCycle a b → (σ * α).SameCycle a b →
      FlatPair (swap a b * σ) α ∧ comps (swap a b * σ) α = comps σ α + 1 ∧
        ¬ SameComp (swap a b * σ) α a b) ∧
    -- (c)
    (∀ d, FlatPair (cut σ α d) (rest h.1 d) ∧
      (∀ x : Rest α d, (cut σ α d x).1 = σ x ∨ ((σ x = d ∨ σ x = α d) ∧
        ((cut σ α d x).1 = σ (σ x) ∨ ((σ (σ x) = d ∨ σ (σ x) = α d) ∧
          (cut σ α d x).1 = σ (σ (σ x)))))) ∧
      ((∃ P Q, Cyc (σ * α) (d :: P ++ α d :: Q) ∧ (P = [] ∨ NewFace σ h.1 d P) ∧
          (Q = [] ∨ NewFace σ h.1 d Q)) ∨
        (∃ P Q, ¬ (σ * α).SameCycle d (α d) ∧ Cyc (σ * α) (d :: P) ∧ Cyc (σ * α) (α d :: Q) ∧
          (P ++ Q = [] ∨ NewFace σ h.1 d (P ++ Q)))) ∧
      ∀ l, Cyc (σ * α) l → d ∉ l → α d ∉ l → NewFace σ h.1 d l) := by
  refine ⟨fun a b => mul_assoc _ _ _, fun a b c => ⟨flat_join h c, (swap_join ?_).2.2⟩,
    fun a b ne cv cf => flat_split h ne cv cf, fun d => ⟨(flat_cut h d).1, next_cut d, ?_⟩⟩
  · exact c.elim (fun c h => c (.of_cycle h)) And.right
  · exact faces_cut h.1 h.2.1 d

end Arche.Lessons.GraphMinors.Surgery
