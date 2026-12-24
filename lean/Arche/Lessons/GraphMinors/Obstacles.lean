import Arche.Lessons.GraphMinors.Faces

/-! Auxiliary lemmas for the theorem of Kuratowski: faces as lists of vertices, subdivisions of the
two obstacles, and step 1, that a planar graph contains neither. -/

open Equiv Equiv.Perm SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.Obstacles
open Faces
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {K : SimpleGraph W}

/-! ### Faces as lists of vertices -/

lemma _root_.Arche.Lessons.GraphMinors.Faces.FaceOf.planar {vs : List V} (h : FaceOf G vs) :
    Planar G := by
  obtain ⟨D, _, σ, α, t, d, _⟩ := h; exact d.planar

lemma _root_.Arche.Lessons.GraphMinors.Faces.FaceOf.rot {A B : List V} (h : FaceOf G (A ++ B)) :
    FaceOf G (B ++ A) := by
  obtain ⟨D, i, σ, α, t, d, l, c, e⟩ := h
  obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  refine ⟨D, i, σ, α, t, d, l₂ ++ l₁, ?_, by simp⟩
  rcases l₂ with _ | ⟨b, l₂⟩
  · simpa using c
  · exact c.rot

lemma _root_.Arche.Lessons.GraphMinors.Faces.FaceOf.rotated {vs ws : List V} (h : FaceOf G vs)
    (r : vs ~r ws) : FaceOf G ws := by
  obtain ⟨n, rfl⟩ := r
  rw [List.rotate_eq_drop_append_take_mod]
  exact FaceOf.rot (by rwa [List.take_append_drop])

/-- One goes round a face along edges. -/
lemma _root_.Arche.Lessons.GraphMinors.Faces.FaceOf.chain {u : V} {A : List V}
    (h : FaceOf G (u :: A)) : (u :: (A ++ [u])).IsChain G.Adj := by
  obtain ⟨D, i, σ, α, t, d, l, c, e⟩ := h
  rcases l with _ | ⟨a, l⟩
  · simp at e
  simp only [List.map_cons, List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have : t a :: (l.map t ++ [t a]) = (a :: (l ++ [a])).map t := by simp
  rw [this, List.isChain_map]
  refine c.2.imp fun x y q => ?_
  rw [← q, d.tail_face]; exact d.dart x

lemma _root_.Arche.Lessons.GraphMinors.Faces.FaceOf.adj {vs : List V} (h : FaceOf G vs) :
    ∀ v ∈ vs, ∃ w, G.Adj v w := by
  obtain ⟨D, i, σ, α, t, d, l, c, rfl⟩ := h
  intro v hv
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
  exact ⟨_, d.dart x⟩

/-- A new vertex is joined to a vertex of a face. -/
lemma add_vertex {u w : V} {A : List V} (h : FaceOf G (u :: A)) (new : ∀ a, ¬ G.Adj w a) :
    FaceOf (G ⊔ edge u w) (u :: w :: u :: A) := by
  classical
  obtain ⟨D, i, σ, α, t, d, l, c, e⟩ := h
  rcases l with _ | ⟨p, l⟩
  · simp at e
  simp only [List.map_cons, List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, inferInstance, _, _, _, pendant d p new, _, (first_faces p).1 _ c,
    by simp [Function.comp_def]⟩

/-- Two vertices of a face are joined. -/
lemma add_edge {u u' : V} {A B : List V} (h : FaceOf G (u :: A ++ u' :: B)) (ne : u ≠ u')
    (na : ¬ G.Adj u u') : FaceOf (G ⊔ edge u u') (u :: u' :: B) := by
  classical
  obtain ⟨D, i, σ, α, t, d, l, c, e⟩ := h
  obtain ⟨l₁, l₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 e
  rcases l₁ with _ | ⟨p, l₁⟩
  · simp at e₁
  rcases l₂ with _ | ⟨p', l₂⟩
  · simp at e₂
  simp only [List.map_cons, List.cons.injEq] at e₁ e₂
  obtain ⟨rfl, rfl⟩ := e₁
  obtain ⟨rfl, rfl⟩ := e₂
  exact ⟨_, inferInstance, _, _, _, chord d c ne na, _, (second_faces c).1,
    by simp [Function.comp_def]⟩

/-! ### Step 1 -/

/-- Two paths of a subdivision with two common vertices belong to the same edge. -/
lemma two_common {b : W → V} {L : W → W → List V} (S : IsSubdiv K G b L) {h k h' k' : W}
    (e : K.Adj h k) (e' : K.Adj h' k') {p q : V} (ne : p ≠ q) (hp : p ∈ full b L h k)
    (hq : q ∈ full b L h k) (hp' : p ∈ full b L h' k') (hq' : q ∈ full b L h' k') :
    s(h, k) = s(h', k') := by
  by_contra d
  have end' : ∀ p, p ∈ full b L h k → p ∈ full b L h' k' →
      (p = b h ∨ p = b k) ∧ (p = b h' ∨ p = b k') := by
    intro p h1 h2
    simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
    have i := S.inner _ _ e
    have i' := S.inner _ _ e'
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    all_goals first
      | exact ⟨by tauto, by tauto⟩
      | exact absurd h2 (h1 ▸ i' _)
      | exact absurd h1 (h2 ▸ i _)
      | exact absurd h2 (S.disj _ _ _ _ e e' d h1)
  have a := end' p hp hp'
  have c := end' q hq hq'
  have inj := S.inj
  apply d
  rw [Sym2.eq_iff]
  have j : ∀ i j, b i = b j → i = j := fun _ _ h => inj h
  grind

/-- The subdivision itself, as a subgraph. -/
def body (K : SimpleGraph W) (b : W → V) (L : W → W → List V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i j, K.Adj i j ∧ ([x, y] <:+: full b L i j ∨ [y, x] <:+: full b L i j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨i, j, e, h⟩ := h.2; exact ⟨i, j, e, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma body_subdiv {b : W → V} {L : W → W → List V} (S : IsSubdiv K G b L) :
    body K b L ≤ G ∧ IsSubdiv K (body K b L) b L := by
  have pair : ∀ i j, K.Adj i j → ∀ x y, [x, y] <:+: full b L i j → G.Adj x y := by
    intro i j e x y h
    simpa using (S.chain i j e).infix h
  refine ⟨?_, S.inj, S.symm, fun i j e => ?_, S.nodup, S.inner, S.disj⟩
  · rintro x y ⟨_, i, j, e, h | h⟩
    exacts [pair i j e x y h, (pair i j e y x h).symm]
  · refine (List.isChain_isInfix _).imp fun x y h => ⟨(pair i j e x y h).ne, i, j, e, Or.inl h⟩

/-- `K` stays connected if an edge is removed. -/
def Robust (K : SimpleGraph W) : Prop :=
  ∀ h k, K.Adj h k → ∀ i j, ReflTransGen (fun i j => K.Adj i j ∧ s(h, k) ≠ s(i, j)) i j

lemma full_nodup {b : W → V} {L : W → W → List V} (S : IsSubdiv K G b L) {h k : W}
    (e : K.Adj h k) : (full b L h k).Nodup := by
  have i := S.inner h k e
  have n := S.nodup h k e
  have ne : b h ≠ b k := fun q => e.ne (S.inj q)
  rw [full, List.nodup_cons, List.nodup_append]
  refine ⟨by simp [i, ne], n, by simp, ?_⟩
  rintro x hx y hy rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  exact i k (hy ▸ hx)

/-- An inner vertex `v` of a path is taken away and its two neighbours are joined. -/
lemma shorten [Finite V] (rob : Robust K) (pl : Planar G) {b : W → V} {L : W → W → List V}
    (S : IsSubdiv K G b L) {h k : W} (e : K.Adj h k) {v : V} {B : List V}
    (hL : L h k = v :: B) :
    ∃ (G' : SimpleGraph V) (L' : W → W → List V), Planar G' ∧ IsSubdiv K G' b L' ∧ L' h k = B ∧
      ∀ i j, s(h, k) ≠ s(i, j) → L' i j = L i j := by
  obtain ⟨le, T⟩ := body_subdiv S
  set Γ := body K b L
  have plΓ : Planar Γ := planar_mono le pl
  have nd := full_nodup S e
  have hv : v ∈ L h k := by rw [hL]; simp
  have vb : ∀ j, b j ≠ v := fun j q => S.inner _ _ e j (q ▸ hv)
  -- the paths of the other edges avoid `v`
  have avoid : ∀ i j, K.Adj i j → s(h, k) ≠ s(i, j) → v ∉ full b L i j := by
    intro i j e' d hv'
    simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv'
    rcases hv' with q | q | q
    exacts [vb _ q.symm, S.disj _ _ _ _ e e' d hv q, vb _ q.symm]
  obtain ⟨w, R, hR⟩ : ∃ w R, B ++ [b k] = w :: R := by
    rcases B with _ | ⟨w, B⟩
    exacts [⟨_, _, rfl⟩, ⟨w, B ++ [b k], rfl⟩]
  have hf : full b L h k = b h :: v :: w :: R := by simp [full, hL, hR]
  have cf := T.chain h k e
  rw [hf] at cf nd
  simp only [List.isChain_cons_cons] at cf
  obtain ⟨c1, c2, c3⟩ := cf
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, n7⟩ := nd
  have wv : w ≠ v := Ne.symm n4
  have tail_in : ∀ z ∈ w :: R, z ∈ ({v}ᶜ : Set V) := by
    rintro z hz rfl
    rcases List.mem_cons.1 hz with q | q
    exacts [n4 q, n5 q]
  -- the subdivision without `v` is connected
  have branch : ∀ i j, Link Γ {v}ᶜ (b i) (b j) := by
    intro i j
    induction rob h k e i j with
    | refl => exact .refl
    | @tail j l _ s ih =>
      refine ih.trans (chain_link (T.chain j l s.1) (fun z hz q => ?_) _ (by simp))
      have q : z = v := q
      exact avoid _ _ s.1 s.2 (q ▸ hz)
  have toB : ∀ z, z ≠ v → (∃ c, Γ.Adj z c) → Link Γ {v}ᶜ (b h) z := by
    intro z zv hz
    obtain ⟨i, j, e', m⟩ : ∃ i j, K.Adj i j ∧ z ∈ full b L i j := by
      obtain ⟨c, _, i, j, e', m | m⟩ := hz
      exacts [⟨i, j, e', m.subset (by simp)⟩, ⟨i, j, e', m.subset (by simp)⟩]
    by_cases d : s(h, k) = s(i, j)
    · have m' : z ∈ full b L h k := by
        rcases Sym2.eq_iff.1 d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact m
        · rw [full_rev (S.symm _ _ e), List.mem_reverse] at m; exact m
      rw [hf] at m'
      rcases List.mem_cons.1 m' with rfl | m'
      · exact .refl
      have m'' := (List.mem_cons.1 m').resolve_left zv
      have k' : b k ∈ w :: R := by rw [← hR]; simp
      exact ((branch h k).trans (chain_link c3 tail_in _ k').symm).trans
        (chain_link c3 tail_in _ m'')
    · refine (branch h i).trans (chain_link (T.chain i j e') (fun y hy q => ?_) _ m)
      have q : y = v := q
      exact avoid _ _ e' d (q ▸ hy)
  have con : ∀ x y, x ≠ v → y ≠ v → (∃ c, Γ.Adj x c) → (∃ c, Γ.Adj y c) → Link Γ {v}ᶜ x y :=
    fun x y h1 h2 h3 h4 => (toB x h1 h3).symm.trans (toB y h2 h4)
  obtain ⟨vs, F, inn⟩ := drop_vertex plΓ v ⟨_, c1.symm⟩ con (fun z hz => by
    -- one of the branch vertices `b h`, `b k` is different from `z`
    have : ∃ i, b i ≠ z := by
      by_contra q; push Not at q
      exact e.ne (S.inj ((q h).trans (q k).symm))
    obtain ⟨i, hi⟩ := this
    obtain ⟨_, rfl, y, _, a, _, yv⟩ := Link.exit ((toB z hz.ne.symm ⟨v, hz.symm⟩).symm.trans
      (branch h i)) (A := {z}) rfl hi
    exact ⟨y, yv, a⟩)
  have hu := inn _ c1.symm
  have hw := inn _ c2
  have pl' : Planar (away Γ v ⊔ edge (b h) w) := by
    by_cases a : (away Γ v).Adj (b h) w
    · rw [sup_edge_of_adj _ a]; exact F.planar
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hu
    have F' := F.rot
    have hw' : w ∈ A₂ ++ A₁ := by
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with q | q | q
      exacts [Or.inr q, absurd q.symm n2, Or.inl q]
    obtain ⟨C₁, C₂, q⟩ := List.append_of_mem hw'
    rw [List.cons_append, q, ← List.cons_append] at F'
    exact (add_edge F' n2 a).planar
  have up : ∀ l : List V, v ∉ l → l.IsChain Γ.Adj → l.IsChain (away Γ v ⊔ edge (b h) w).Adj := by
    intro l hl c
    refine List.IsChain.imp_of_mem_imp (fun x y hx hy a => Or.inl ⟨a, ?_, ?_⟩) c
    · rintro rfl; exact hl hx
    · rintro rfl; exact hl hy
  have nB : v ∉ B ∧ B.Nodup := by have := S.nodup h k e; rw [hL] at this; simpa using this
  obtain ⟨L', S', l1, l2⟩ := T.modify (G' := away Γ v ⊔ edge (b h) w) e B nB.2
    (fun j q => S.inner _ _ e j (by rw [hL]; exact List.mem_cons_of_mem _ q))
    (fun i j e' d z hz => S.disj _ _ _ _ e e' d (by rw [hL]; exact List.mem_cons_of_mem _ hz))
    (by
      rw [hR, List.isChain_cons_cons]
      exact ⟨Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, n2⟩),
        up _ (fun m => tail_in _ m rfl) c3⟩)
    (fun i j e' d => up _ (avoid i j e' d) (T.chain i j e'))
  exact ⟨_, L', pl', S', l1, l2⟩

/-- If a planar graph contains a subdivision of `K`, then `K` is planar. -/
lemma planar_of_subdiv [Finite V] [Fintype W] (rob : Robust K) : ∀ (n : ℕ) (G : SimpleGraph V)
    (b : W → V) (L : W → W → List V), ∑ i, ∑ j, (L i j).length = n → Planar G →
    IsSubdiv K G b L → Planar K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G b L hn pl S
    by_cases inn : ∃ h k, K.Adj h k ∧ L h k ≠ []
    · obtain ⟨h, k, e, ne⟩ := inn
      obtain ⟨v, B, hL⟩ := List.exists_cons_of_ne_nil ne
      obtain ⟨G', L', pl', S', l1, l2⟩ := shorten rob pl S e hL
      refine ih _ ?_ G' b L' rfl pl' S'
      have le : ∀ i j, (L' i j).length ≤ (L i j).length := by
        intro i j
        by_cases d : s(h, k) = s(i, j)
        · rcases Sym2.eq_iff.1 d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [l1, hL]; simp
          · rw [S'.symm _ _ e, S.symm _ _ e, l1, hL]; simp
        · rw [l2 i j d]
      rw [← hn]
      refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => le i j)
        ⟨h, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => le h j) ⟨k, Finset.mem_univ _, ?_⟩⟩
      rw [l1, hL]; simp
    · push Not at inn
      refine planar_of_inj b S.inj (fun i j e => ?_) pl
      have := S.chain i j e
      rw [full, inn i j e] at this
      simpa using this

/-- A graph for which every rotation that joins all darts has positive genus is not planar. -/
lemma not_planar [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pos : Graphs.KFive.PositiveGenus G) (con : ∀ a b, ReflTransGen G.Adj a b)
    (some : ∃ a b, G.Adj a b) : ¬ Planar G := by
  rintro ⟨σ, r, f⟩
  have d := Draw.ofRotation r f
  have one : ∀ x y : G.Dart, SameComp σ (Graphs.KFive.reversal G) x y := by
    have key : ∀ a b, ReflTransGen G.Adj a b → ∀ x y : G.Dart, x.fst = a → y.fst = b →
        SameComp σ (Graphs.KFive.reversal G) x y := by
      intro a b l
      induction l with
      | refl => exact fun x y hx hy => .of_cycle ((r x y).2 (hx.trans hy.symm))
      | @tail b c _ s ih =>
        intro x y hx hy
        exact ((ih x ⟨(b, c), s⟩ hx rfl).trans (.right _)).trans (.of_cycle ((r _ _).2 hy.symm))
    exact fun x y => key _ _ (con _ _) x y rfl rfl
  have back : ∀ (p : Perm G.Dart) (x : G.Dart), ∃ i : ℕ, (p ^ i) (p x) = x := fun p x =>
    (SameCycle.refl p x).apply_left.exists_nat_pow_eq
  let R : G.Dart → G.Dart → Prop := fun a b => σ a = b ∨ Graphs.KFive.reversal G a = b
  have pw : ∀ (p : Perm G.Dart), (∀ x, R x (p x)) → ∀ i x, ReflTransGen R x ((p ^ i) x) := by
    intro p hp i x
    induction i with
    | zero => exact .refl
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact ih.tail (hp _)
  have tr : Graphs.Genus.TransitivePair σ (Graphs.KFive.reversal G) := by
    intro x y
    have : ReflTransGen R x y ∧ ReflTransGen R y x := by
      refine SameComp.lift (r := fun x y => ReflTransGen R x y ∧ ReflTransGen R y x)
        ⟨fun _ => ⟨.refl, .refl⟩, And.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
        (fun x => ⟨.single (Or.inl rfl), ?_⟩) (fun x => ⟨.single (Or.inr rfl), ?_⟩) (one x y)
      · obtain ⟨i, hi⟩ := back σ x
        have := pw σ (fun _ => Or.inl rfl) i (σ x); rwa [hi] at this
      · obtain ⟨i, hi⟩ := back (Graphs.KFive.reversal G) x
        have := pw _ (fun _ => Or.inr rfl) i (Graphs.KFive.reversal G x); rwa [hi] at this
    exact this.1
  obtain ⟨g, hg, eq⟩ := pos σ r tr
  have e := f.2.2
  rw [cyc_eq_z, cyc_eq_z, cyc_eq_z, eq] at e
  obtain ⟨a, b, ab⟩ := some
  have : 1 ≤ comps σ (Graphs.KFive.reversal G) := by
    have : Nonempty (Quot fun a b => σ a = b ∨ Graphs.KFive.reversal G a = b) :=
      ⟨Quot.mk _ ⟨(a, b), ab⟩⟩
    exact Nat.card_pos
  omega

lemma K5_robust : Robust K5 := by
  intro h k e i j
  by_cases ij : i = j
  · subst ij; exact .refl
  by_cases d : s(h, k) = s(i, j)
  · obtain ⟨m, m1, m2⟩ : ∃ m, m ≠ i ∧ m ≠ j :=
      (by decide : ∀ i j : Fin 5, ∃ m, m ≠ i ∧ m ≠ j) i j
    refine .tail (.single ⟨m1.symm, ?_⟩) ⟨m2, ?_⟩
    · rw [d, sym_ne]; exact ⟨fun h => m2 h.2.symm, fun h => ij h.2.symm⟩
    · rw [d, sym_ne]; exact ⟨fun h => m1 h.1.symm, fun h => ij h.1⟩
  · exact .single ⟨ij, d⟩

lemma K33_robust : Robust K33 := by
  intro h k e i j
  -- a path with at most three edges
  have : ∃ p q, (i = p ∨ K33.Adj i p ∧ s(h, k) ≠ s(i, p)) ∧
      (p = q ∨ K33.Adj p q ∧ s(h, k) ≠ s(p, q)) ∧ (q = j ∨ K33.Adj q j ∧ s(h, k) ≠ s(q, j)) := by
    simp only [sym_ne, completeBipartiteGraph_adj] at e ⊢
    revert h k i j
    set_option synthInstance.maxHeartbeats 400000 in
    set_option synthInstance.maxSize 4000 in
    set_option maxRecDepth 100000 in
    decide
  obtain ⟨p, q, h1, h2, h3⟩ := this
  have st : ∀ {i j}, (i = j ∨ K33.Adj i j ∧ s(h, k) ≠ s(i, j)) →
      ReflTransGen (fun i j => K33.Adj i j ∧ s(h, k) ≠ s(i, j)) i j := by
    rintro i j (rfl | h)
    exacts [.refl, .single h]
  exact ((st h1).trans (st h2)).trans (st h3)

/-- Step 1. A planar graph contains no subdivision of `K5` or `K33`. -/
theorem step1 [Finite V] (pl : Planar G) : ¬ HasSubdiv K5 G ∧ ¬ HasSubdiv K33 G := by
  classical
  have con : ∀ {W : Type} {K : SimpleGraph W} (h k : W), K.Adj h k → Robust K →
      ∀ i j, ReflTransGen K.Adj i j := fun h k e r i j =>
    (r h k e i j).lift id fun _ _ h => h.1
  have e5 : K5.Adj 0 1 := by simp
  have e33 : K33.Adj (.inl 0) (.inr 0) := by simp
  constructor
  · rintro ⟨b, L, S⟩
    refine not_planar (Graphs.KFive.kFive K5 (Or.inl ⟨by simp, by simp⟩)) (con _ _ e5 K5_robust)
      ⟨_, _, e5⟩ (planar_of_subdiv K5_robust _ G b L rfl pl S)
  · rintro ⟨b, L, S⟩
    refine not_planar (Graphs.KFive.kFive K33 (Or.inr ⟨Sum.isLeft, ?_, ?_⟩))
      (con _ _ e33 K33_robust) ⟨_, _, e33⟩ (planar_of_subdiv K33_robust _ G b L rfl pl S)
    · decide
    · rintro (i | i) (j | j) <;> simp

/-! ### Two ways to find an obstacle -/

/-- A subdivision of `K33` from nine paths between `c 0, c 1, c 2` and `d 0, d 1, d 2`. -/
lemma K33_build (c d : Fin 3 → V) (P : Fin 3 → Fin 3 → List V)
    (hc : Function.Injective c) (hd : Function.Injective d) (cd : ∀ i j, c i ≠ d j)
    (ch : ∀ i j, (c i :: (P i j ++ [d j])).IsChain G.Adj) (nd : ∀ i j, (P i j).Nodup)
    (inn : ∀ i j k, c k ∉ P i j ∧ d k ∉ P i j)
    (dis : ∀ i j i' j', ¬ (i = i' ∧ j = j') → (P i j).Disjoint (P i' j')) : HasSubdiv K33 G := by
  let M : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V
    | .inl i, .inr j => P i j
    | .inr j, .inl i => (P i j).reverse
    | _, _ => []
  refine ⟨Sum.elim c d, M, hc.sumElim hd cd, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) e <;> simp [M] at e ⊢
  · rintro (i | i) (j | j) e
    · simp at e
    · exact ch i j
    · have := List.isChain_reverse.2 ((ch j i).imp fun _ _ h => h.symm)
      simpa [full, M] using this
    · simp at e
  · rintro (i | i) (j | j) e <;> simp [M, nd]
  · rintro (i | i) (j | j) e (q | q) <;> simp [M, inn]
  · rintro (i | i) (j | j) (i' | i') (j' | j') e e' d <;> simp at e e' <;>
      simp only [M, List.disjoint_reverse_left, List.disjoint_reverse_right] <;>
      apply dis <;> rintro ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap] at d

/-- `x` and `y` are neighbours, and on a cycle there are, in this order, neighbours `b, b'` of `y`
and between them neighbours `a', a` of `x`. The groups are `{x, b, b'}` and `{y, a', a}`. -/
lemma K33_of_four {x y b a' b' a : V} {A₁ A₂ A₃ A₄ : List V} (xy : G.Adj x y)
    (nd : (x :: y :: (b :: A₁ ++ a' :: A₂ ++ b' :: A₃ ++ a :: A₄)).Nodup)
    (c₁ : (b :: (A₁ ++ [a'])).IsChain G.Adj) (c₂ : (a' :: (A₂ ++ [b'])).IsChain G.Adj)
    (c₃ : (b' :: (A₃ ++ [a])).IsChain G.Adj) (c₄ : (a :: (A₄ ++ [b])).IsChain G.Adj)
    (hb : G.Adj y b) (hb' : G.Adj y b') (ha : G.Adj x a) (ha' : G.Adj x a') :
    HasSubdiv K33 G := by
  have r₂ : (b' :: (A₂.reverse ++ [a'])).IsChain G.Adj := by
    simpa using List.isChain_reverse.2 (c₂.imp fun _ _ h => h.symm)
  have r₄ : (b :: (A₄.reverse ++ [a])).IsChain G.Adj := by
    simpa using List.isChain_reverse.2 (c₄.imp fun _ _ h => h.symm)
  let P : Fin 3 → Fin 3 → List V := ![![[], [], []], ![[], A₁, A₄.reverse], ![[], A₂.reverse, A₃]]
  have mem : ∀ v i j, v ∈ P i j → (i = 1 ∧ j = 1 ∧ v ∈ A₁) ∨ (i = 1 ∧ j = 2 ∧ v ∈ A₄) ∨
      (i = 2 ∧ j = 1 ∧ v ∈ A₂) ∨ (i = 2 ∧ j = 2 ∧ v ∈ A₃) := by
    intro v i j; fin_cases i <;> fin_cases j <;> simp [P]
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
    List.cons_append] at nd
  refine K33_build ![x, b, b'] ![y, a', a] P ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [P] using xy
    · simpa [P] using ha'
    · simpa [P] using ha
    · simpa [P] using hb.symm
    · exact c₁
    · exact r₄
    · simpa [P] using hb'.symm
    · exact r₂
    · exact c₃
  · intro i j; fin_cases i <;> fin_cases j <;> simp [P] <;> grind
  · intro i j k
    constructor <;> intro m <;> have m := mem _ _ _ m <;> fin_cases k <;> simp at m <;> grind
  · intro i j i' j' ne v h h'
    have h := mem v i j h
    have h' := mem v i' j' h'
    grind

/-- `x` and `y` are neighbours and have three common neighbours on a cycle. -/
lemma K5_of_three {x y c₁ c₂ c₃ : V} {A₁ A₂ A₃ : List V} (xy : G.Adj x y)
    (nd : (x :: y :: (c₁ :: A₁ ++ c₂ :: A₂ ++ c₃ :: A₃)).Nodup)
    (h₁ : (c₁ :: (A₁ ++ [c₂])).IsChain G.Adj) (h₂ : (c₂ :: (A₂ ++ [c₃])).IsChain G.Adj)
    (h₃ : (c₃ :: (A₃ ++ [c₁])).IsChain G.Adj)
    (n₁ : G.Adj x c₁ ∧ G.Adj y c₁) (n₂ : G.Adj x c₂ ∧ G.Adj y c₂) (n₃ : G.Adj x c₃ ∧ G.Adj y c₃) :
    HasSubdiv K5 G := by
  have r : ∀ {a b : V} {A : List V}, (a :: (A ++ [b])).IsChain G.Adj →
      (b :: (A.reverse ++ [a])).IsChain G.Adj := fun h => by
    simpa using List.isChain_reverse.2 (h.imp fun _ _ h => h.symm)
  let L : Fin 5 → Fin 5 → List V := ![![[], [], [], [], []], ![[], [], [], [], []],
    ![[], [], [], A₁, A₃.reverse], ![[], [], A₁.reverse, [], A₂], ![[], [], A₃, A₂.reverse, []]]
  have mem : ∀ v i j, v ∈ L i j → (s(i, j) = s(2, 3) ∧ v ∈ A₁) ∨ (s(i, j) = s(3, 4) ∧ v ∈ A₂) ∨
      (s(i, j) = s(4, 2) ∧ v ∈ A₃) := by
    intro v i j; fin_cases i <;> fin_cases j <;> simp [L]
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
    List.cons_append] at nd
  refine ⟨![x, y, c₁, c₂, c₃], L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j _; fin_cases i <;> fin_cases j <;> simp [L]
  · intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl e
      | exact h₁ | exact h₂ | exact h₃ | exact r h₁ | exact r h₂ | exact r h₃
      | (simp [full, L, xy, xy.symm, n₁, n₂, n₃, n₁.1.symm, n₁.2.symm, n₂.1.symm, n₂.2.symm,
          n₃.1.symm, n₃.2.symm])
  · intro i j _; fin_cases i <;> fin_cases j <;> simp [L] <;> grind
  · intro i j _ k m
    have m := mem _ _ _ m
    fin_cases k <;> simp at m <;> grind
  · intro i j i' j' _ _ ne v h h'
    have h := mem v i j h
    have h' := mem v i' j' h'
    grind

end Arche.Lessons.GraphMinors.Obstacles
