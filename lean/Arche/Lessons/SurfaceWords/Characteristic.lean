import Arche.Lessons.SurfaceWords.Complexes

/-! The Euler characteristic of a triangulated closed surface is at most 2.

A flag is a triangle with an order of its vertices. The involutions `r0`, `r1`, `r2` change its first
vertex, its first edge and its triangle. By comb.graphs.genus.proof (`factor` and `scan` in
`Graphs/Genus.lean`) the numbers of cycles of `r1 r2`, `r2 r0` and `r1 r0` are together at most the number
of flags plus twice the number of orbits, and there are at most two orbits. -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
open Arche.Lessons.SurfaceWords.Complexes
namespace Arche.Lessons.SurfaceWords.Characteristic
noncomputable section

section perms
variable {D : Type*}

/-- For two involutions without fixed points, `x` and `b x` lie in different cycles of `ab`. -/
lemma not_same [Finite D] {a b : Perm D} (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) (x : D) : ¬ (a * b).SameCycle x (b x) := by
  classical
  have := Fintype.ofFinite D
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  -- `b (ab)^n x = x`; move the letters from the outside to the inside.
  have key : ∀ n x, ((a * b) ^ n) x ≠ b x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x e
      rcases n with _ | _ | n
      · exact fb x e.symm
      · rw [pow_one] at e; exact fa _ e
      · -- `a b (ab)^n (a b x) = b x` gives `(ab)^n y = b y` for `y = a b x`.
        apply ih n (by omega) (a (b x))
        rw [pow_succ', pow_succ] at e
        simp only [Perm.mul_apply] at e
        have := congrArg a e
        rw [ha] at this
        have k := congrArg b this
        rw [hb] at k; exact k
  exact key n x hn

/-- If `f` is constant on the orbits of two involutions `a, b` without fixed points, then over each
value of `f` there are at least two cycles of `ab`. -/
lemma two_cycles [Fintype D] [DecidableEq D] {T : Type*} [Fintype T] {a b : Perm D}
    (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x)
    (f : D → T) (ia : ∀ x, f (a x) = f x) (ib : ∀ x, f (b x) = f x) (sur : Function.Surjective f) :
    2 * Fintype.card T ≤ z (a * b) := by
  choose g hg using sur
  have inv {x y : D} (h : (a * b).SameCycle x y) : f x = f y := by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ia, ib]; exact ih
  let e : T ⊕ T → Cyc (a * b) := Sum.elim (fun t => cyc _ (g t)) (fun t => cyc _ (b (g t)))
  have inj : Function.Injective e := by
    rintro (t | t) (u | u) h
    · have := inv (cyc_eq.mp h); rw [hg, hg] at this; rw [this]
    · have h := cyc_eq.mp h
      have := inv h; rw [ib, hg, hg] at this; subst this
      exact absurd h (not_same ha hb fa fb _)
    · have h := cyc_eq.mp h
      have := inv h; rw [ib, hg, hg] at this; subst this
      exact absurd h.symm (not_same ha hb fa fb _)
    · have := inv (cyc_eq.mp h); rw [ib, ib, hg, hg] at this; rw [this]
  rw [z_eq, two_mul, ← Fintype.card_sum, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective e inj

/-- The count of comb.graphs.genus.proof for two permutations that are not assumed to be transitive:
`c` is constant on their orbits. -/
lemma count_with_orbits [Fintype D] [DecidableEq D] (p q : Perm D) :
    ∃ c : D → D, (∀ x, c (p x) = c x) ∧ (∀ x, c (q x) = c x) ∧
      z p + z q + z (p * q) ≤ Fintype.card D + 2 * num c := by
  obtain ⟨l, sl, pl, kl⟩ := factor p
  obtain ⟨m, sm, pm, km⟩ := factor q
  obtain ⟨r, sr, pr, kr⟩ := factor (p * q)⁻¹
  have inv : z (p * q)⁻¹ = z (p * q) := equal (by intro x y; rw [same, same, sameCycle_inv])
  have s : Swaps (l ++ m ++ r) := by
    intro t ht
    simp only [List.mem_append] at ht
    exact ht.elim (fun h => h.elim (sl t) (sm t)) (sr t)
  obtain ⟨c, g, h, eq⟩ := scan _ s
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [← pl]; exact product fun t ht => h t (by simp [ht])
  · rw [← pm]; exact product fun t ht => h t (by simp [ht])
  · simp [pl, pm, pr, oneCount] at eq
    omega

/-- Three involutions without fixed points that connect all elements: the products have together at most
`|D| + 4` cycles. -/
lemma three_involutions [Fintype D] [DecidableEq D] (r0 r1 r2 : Perm D)
    (h0 : ∀ x, r0 (r0 x) = x) (h1 : ∀ x, r1 (r1 x) = x) (h2 : ∀ x, r2 (r2 x) = x) (o : D)
    (conn : ∀ S : D → Prop, S o → (∀ x, S x → S (r0 x)) → (∀ x, S x → S (r1 x)) →
      (∀ x, S x → S (r2 x)) → ∀ x, S x) :
    z (r1 * r2) + z (r2 * r0) + z (r1 * r0) ≤ Fintype.card D + 4 := by
  obtain ⟨c, cp, cq, le⟩ := count_with_orbits (r1 * r2) (r2 * r0)
  have e : r1 * r2 * (r2 * r0) = r1 * r0 := by
    ext x; simp only [Perm.mul_apply]; rw [h2]
  rw [e] at le
  -- `c` has the same value at `r0 x`, `r1 x` and `r2 x`.
  have c1 (x) : c (r1 x) = c (r2 x) := by
    have := cp (r2 x); rwa [Perm.mul_apply, h2] at this
  have c0 (x) : c (r0 x) = c (r2 x) := by
    have := cq (r0 x); rw [Perm.mul_apply, h0] at this; exact this.symm
  have all := conn (fun x => (c x = c o ∧ c (r2 x) = c (r2 o)) ∨ (c x = c (r2 o) ∧ c (r2 x) = c o))
    (Or.inl ⟨rfl, rfl⟩)
    (fun x h => by rw [c0, ← c0 (r0 x), h0]; tauto)
    (fun x h => by rw [c1, ← c1 (r1 x), h1]; tauto)
    (fun x h => by rw [h2]; tauto)
  have : num c ≤ 2 := by
    refine (card_le_card (t := {c o, c (r2 o)}) fun y hy => ?_).trans card_le_two
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    have := all x
    simp only [mem_insert, mem_singleton]; tauto
  omega

end perms

section flags
variable {V : Type*} [DecidableEq V] {K : Finset (Finset V)}

/-- A triangle with an order `v, w, x` of its vertices. -/
abbrev Flag (K : Finset (Finset V)) := {f : V × V × V // Tri K f.1 f.2.1 f.2.2}

/-- The other triangle at an edge. -/
lemma other (s : IsSurface K) (f : Flag K) :
    ∃ y, y ≠ f.1.2.2 ∧ ∀ x, Tri K f.1.1 f.1.2.1 x ↔ x = f.1.2.2 ∨ x = y := by
  obtain ⟨a, b, ab, h⟩ := two_triangles s (f.2.adj s)
  rcases (h _).mp f.2 with e | e
  · exact ⟨b, e ▸ ab.symm, by rw [e]; exact h⟩
  · exact ⟨a, e ▸ ab, by rw [e]; intro x; rw [h, or_comm]⟩

/-- Change the vertex. -/
def r0 (K : Finset (Finset V)) : Perm (Flag K) :=
  Function.Involutive.toPerm (fun f => ⟨(f.1.2.1, f.1.1, f.1.2.2), f.2.swap⟩) fun _ => rfl
/-- Change the edge. -/
def r1 (K : Finset (Finset V)) : Perm (Flag K) :=
  Function.Involutive.toPerm (fun f => ⟨(f.1.1, f.1.2.2, f.1.2.1), f.2.flip⟩) fun _ => rfl
/-- Change the triangle. -/
def r2 (s : IsSurface K) : Perm (Flag K) :=
  Function.Involutive.toPerm
    (fun f => ⟨(f.1.1, f.1.2.1, (other s f).choose),
      ((other s f).choose_spec.2 _).mpr (Or.inr rfl)⟩) fun f => by
    apply Subtype.ext
    let g : Flag K := ⟨(f.1.1, f.1.2.1, (other s f).choose),
      ((other s f).choose_spec.2 _).mpr (Or.inr rfl)⟩
    have h1 := (other s f).choose_spec
    have h2 := (other s g).choose_spec
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (other s g).choose = f.1.2.2
    exact ((h1.2 _).mp ((h2.2 _).mpr (Or.inr rfl))).resolve_right h2.1

lemma r2_ne (s : IsSurface K) (f : Flag K) : r2 s f ≠ f := fun e =>
  (other s f).choose_spec.1 (congrArg (fun f : Flag K => f.1.2.2) e)

lemma r2_spec (s : IsSurface K) (f : Flag K) (x : V) (h : Tri K f.1.1 f.1.2.1 x) (ne : x ≠ f.1.2.2) :
    r2 s f = ⟨(f.1.1, f.1.2.1, x), h⟩ := by
  have := (((other s f).choose_spec.2 x).mp h).resolve_left ne
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl this.symm))

/-- The three involutions connect all flags, because the triangles at a vertex form a cycle and the
graph is connected. -/
lemma flags_connected (s : IsSurface K) (S : Flag K → Prop) (o : Flag K) (ho : S o)
    (h0 : ∀ x, S x → S (r0 K x)) (h1 : ∀ x, S x → S (r1 K x)) (h2 : ∀ x, S x → S (r2 s x)) :
    ∀ x, S x := by
  -- An edge `vw` is good if both its flags are in `S`; one of them is enough.
  have edge (v w a b) (ha : Tri K v w a) (hb : Tri K v w b) (h : S ⟨(v, w, a), ha⟩) :
      S ⟨(v, w, b), hb⟩ := by
    by_cases e : b = a
    · subst e; exact h
    · rw [← r2_spec s ⟨(v, w, a), ha⟩ b hb e]; exact h2 _ h
  let good (v w : V) : Prop := ∀ a (ha : Tri K v w a), S ⟨(v, w, a), ha⟩
  have vertex (v a b) (ha : (graph K).Adj v a) (hb : (graph K).Adj v b) (h : good v a) : good v b := by
    refine link_induction s v (good v) (fun w x t h => ?_) ha hb h
    intro b hb
    exact edge v x w b t.flip hb (h1 _ (h x t))
  have across (v w) (hv : (graph K).Adj v w) (h : good v w) : good w v := by
    intro b hb
    exact h0 _ (h b hb.swap)
  have all (v w : V) (p : (graph K).Reachable v w) (h : ∀ a, (graph K).Adj v a → good v a) :
      ∀ a, (graph K).Adj w a → good w a := by
    obtain ⟨p⟩ := p
    induction p with
    | nil => exact h
    | cons e p ih =>
      exact ih fun a ha => vertex _ _ a e.symm ha (across _ _ e (h _ e))
  have start : ∀ a, (graph K).Adj o.1.1 a → good o.1.1 a := fun a ha =>
    vertex _ _ a (o.2.adj s) ha fun b hb => edge _ _ _ b o.2 hb ho
  exact fun x => all o.1.1 x.1.1 (s.conn.preconnected _ _) start _ (x.2.adj s) _ x.2

/-- top.surfaces.few-vertices.proof uses `χ ≤ 2` for the complexes of (b) of top.surfaces.words. -/
theorem chi_le_two [Fintype V] (s : IsSurface K) : chi K ≤ 2 := by
  classical
  obtain ⟨v⟩ := s.conn.nonempty
  have third (v w) (h : (graph K).Adj v w) : ∃ x, Tri K v w x := by
    obtain ⟨a, b, -, h⟩ := two_triangles s h
    exact ⟨a, (h a).mpr (Or.inl rfl)⟩
  obtain ⟨w, vw⟩ := exists_neighbour s v
  obtain ⟨x, t⟩ := third v w vw
  have f0 (f : Flag K) : r0 K f ≠ f := fun e => f.2.1 (congrArg (fun f : Flag K => f.1.2.1) e)
  have f1 (f : Flag K) : r1 K f ≠ f := fun e => f.2.2.2.1 (congrArg (fun f : Flag K => f.1.2.2) e)
  have i0 (f : Flag K) : r0 K (r0 K f) = f := rfl
  have i1 (f : Flag K) : r1 K (r1 K f) = f := rfl
  have i2 (f : Flag K) : r2 s (r2 s f) = f := Function.Involutive.toPerm_involutive _ f
  have le := three_involutions (r0 K) (r1 K) (r2 s) i0 i1 i2 ⟨(v, w, x), t⟩
    fun S ho h0 h1 h2 => flags_connected s S _ ho h0 h1 h2
  -- two cycles for each vertex
  have a := two_cycles i1 i2 f1 (r2_ne s) (fun f : Flag K => f.1.1) (fun _ => rfl) (fun _ => rfl)
    fun v => by
      obtain ⟨w, vw⟩ := exists_neighbour s v
      obtain ⟨x, t⟩ := third v w vw
      exact ⟨⟨(v, w, x), t⟩, rfl⟩
  -- two cycles for each edge
  have em (f : Flag K) : {f.1.1, f.1.2.1} ∈ edges K :=
    mem_filter.mpr ⟨(f.2.adj s).2, card_pair f.2.1⟩
  have b := two_cycles i2 i0 (r2_ne s) f0 (fun f : Flag K => (⟨{f.1.1, f.1.2.1}, em f⟩ : edges K))
    (fun _ => rfl) (fun f => Subtype.ext (pair_comm _ _))
    fun ⟨e, he⟩ => by
      obtain ⟨hK, h2⟩ := mem_filter.mp he
      obtain ⟨v, w, vw, rfl⟩ := card_eq_two.mp h2
      obtain ⟨x, t⟩ := third v w ⟨vw, hK⟩
      exact ⟨⟨(v, w, x), t⟩, rfl⟩
  -- two cycles for each triangle
  have tm (f : Flag K) : {f.1.1, f.1.2.1, f.1.2.2} ∈ triangles K :=
    mem_filter.mpr ⟨f.2.2.2.2, card_eq_three.mpr ⟨_, _, _, f.2.1, f.2.2.1, f.2.2.2.1, rfl⟩⟩
  have c := two_cycles i1 i0 f1 f0
    (fun f : Flag K => (⟨{f.1.1, f.1.2.1, f.1.2.2}, tm f⟩ : triangles K))
    (fun f => Subtype.ext (congrArg (insert f.1.1) (pair_comm _ _)))
    (fun f => Subtype.ext (insert_comm _ _ _))
    fun ⟨e, he⟩ => by
      obtain ⟨hK, h3⟩ := mem_filter.mp he
      obtain ⟨v, w, x, vw, vx, wx, rfl⟩ := card_eq_three.mp h3
      exact ⟨⟨(v, w, x), vw, vx, wx, hK⟩, rfl⟩
  -- two flags for each flag of an edge: `|flags| = 4E`
  have d : Fintype.card (Flag K) ≤ 4 * (edges K).card := by
    have := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Flag K))) (t := (univ : Finset (edges K)))
      (f := fun f => ⟨{f.1.1, f.1.2.1}, em f⟩) (fun _ _ => mem_univ _) 4 fun e _ => by
        by_cases ne : ∃ f : Flag K, (⟨{f.1.1, f.1.2.1}, em f⟩ : edges K) = e
        · obtain ⟨f, hf⟩ := ne
          refine (card_le_card (t := {f, r2 s f, r0 K f, r0 K (r2 s f)}) fun g hg => ?_).trans card_le_four
          have hg : ({g.1.1, g.1.2.1} : Finset V) = {f.1.1, f.1.2.1} :=
            congrArg Subtype.val ((mem_filter.mp hg).2.trans hf.symm)
          -- a flag at the same vertex and edge
          have key (g : Flag K) (h1 : g.1.1 = f.1.1) (h2 : g.1.2.1 = f.1.2.1) :
              g = f ∨ g = r2 s f := by
            obtain ⟨⟨a, b, x⟩, t⟩ := g
            dsimp only at h1 h2
            subst h1; subst h2
            by_cases e : x = f.1.2.2
            · exact Or.inl (Subtype.ext (Prod.ext rfl (Prod.ext rfl e)))
            · exact Or.inr (r2_spec s f x t e).symm
          have cases : (g.1.1 = f.1.1 ∧ g.1.2.1 = f.1.2.1) ∨ (g.1.1 = f.1.2.1 ∧ g.1.2.1 = f.1.1) := by
            have m1 : g.1.1 ∈ ({f.1.1, f.1.2.1} : Finset V) := hg ▸ mem_insert_self _ _
            have m2 : g.1.2.1 ∈ ({f.1.1, f.1.2.1} : Finset V) := hg ▸ by simp
            have := g.2.1
            simp only [mem_insert, mem_singleton] at m1 m2
            rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
            · exact absurd (m1.trans m2.symm) this
            · exact Or.inl ⟨m1, m2⟩
            · exact Or.inr ⟨m1, m2⟩
            · exact absurd (m1.trans m2.symm) this
          simp only [mem_insert, mem_singleton]
          rcases cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := key g h1 h2; tauto
          · rcases key (r0 K g) h2 h1 with e | e
            · right; right; left; rw [← e]; rfl
            · right; right; right; rw [← e]; rfl
        · rw [filter_eq_empty_iff.mpr fun f _ h => ne ⟨f, h⟩]; simp
    simpa using this
  rw [Fintype.card_coe] at b c
  unfold chi
  omega

end flags

end
end Arche.Lessons.SurfaceWords.Characteristic
