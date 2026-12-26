import Arche.Lessons.Species.Dissymmetry
import Arche.Lessons.Species.FalseEqualCounts
import Arche.Lessons.Graphs.Joyal

/-!
Maps, and trees with a head and a tail (`comb.series.pointings.proof`). Both species are compared
with forests of rooted trees that carry a structure on the set of roots. A rooted tree is given by
the map that sends each vertex to the next one on the way to the root (`Species/ParentMaps.lean`).
-/

namespace Arche.Lessons.Next.N7Series.Pointings
open Species.Shared Species.Shared.Joyal Species.ParentMaps Species.RootCuts Graphs.Pitman Function
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {F : Joyal} {U V : Type} [Finite U] [Finite V]

/-! ### The species -/

/-- `M`: the maps `U → U` for `U ≠ ∅`; `σ` carries `f` to `σ f σ⁻¹`. -/
def selfMaps : Joyal where
  Str U _ := {_f : U → U // Nonempty U}
  map σ f := ⟨σ ∘ f.1 ∘ σ.symm, f.2.map σ⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `W`: the trees with a marked head and a marked tail, which may be equal. -/
def headTail : Joyal where
  Str U _ := {t : SimpleGraph U × U × U // t.1.IsTree}
  map σ t := ⟨(t.1.1.comap σ.symm, σ t.1.2.1, σ t.1.2.2),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-! ### Forests with a structure on the roots -/

/-- All forests, given by the maps that lead each vertex to its root. -/
abbrev allForests : Joyal := forests fun _ => True

/-- The roots go to the roots. -/
def moveRoots (σ : U ≃ V) (g : U → U) : {x // g x = x} ≃ {y // (σ ∘ g ∘ σ.symm) y = y} :=
  σ.subtypeEquiv fun x => by simp

/-- Forests with a structure of `F` on the set of roots. -/
def onRoots (F : Joyal) : Joyal where
  Str U _ := Σ g : allForests.Str U, F.Str {x // g.1 x = x}
  map σ t := ⟨allForests.map σ t.1, F.map (moveRoots σ t.1.1) t.2⟩
  fin _ _ := inferInstance
  map_id t := Sigma.ext rfl (heq_of_eq (F.map_eq_self (fun _ => rfl) t.2))
  map_comp σ τ t := Sigma.ext rfl (heq_of_eq ((F.map_eq_map (fun _ => rfl) t.2).trans
    (F.map_comp (moveRoots σ t.1.1) (moveRoots τ (allForests.map σ t.1).1) t.2)))

/-- The partition and the trees, without the structure on the set of blocks. -/
def bare (t : (comp F maps).Str U) : (comp (ofSize fun _ => True) maps).Str U :=
  ⟨t.1, ⟨trivial⟩, t.2.2⟩

/-- Each block has one root. -/
def rootOf (t : (comp (ofSize fun _ => True) maps).Str U) :
    Quotient t.1 ≃ {x // blockMap t x = x} where
  toFun q := ⟨(top (t.2.2 q)).1, (blockMap_fixed t _).mpr rfl⟩
  invFun x := Quotient.mk t.1 x.1
  left_inv q := (top (t.2.2 q)).2
  right_inv x := Subtype.ext (congrArg Subtype.val ((blockMap_fixed t ⟨x.1, rfl⟩).mp x.2)).symm

/-- A partition into rooted trees with a structure of `F` on the set of blocks is a forest with a
structure of `F` on the set of roots. -/
def compOnRoots (F : Joyal) : Iso (comp F maps) (onRoots F) where
  app U _ := Equiv.trans
    (β := Σ t : (comp (ofSize fun _ => True) maps).Str U, F.Str (Quotient t.1))
    ⟨fun t => ⟨bare t, t.2.1⟩, fun s => ⟨s.1.1, s.2, s.1.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    (Equiv.sigmaCongr ((forestsIso fun _ => True).app U) fun t => F.mapEquiv (rootOf t))
  nat {U V} _ _ σ t := by
    refine Sigma.ext rfl (heq_of_eq (F.map_square (fun q => ?_) t.2.1))
    refine (rootOf (bare ((comp F maps).map σ t))).symm.injective ?_
    refine (Equiv.symm_apply_apply _ _).trans ?_
    exact congrArg (blocks σ t.1) ((rootOf (bare t)).symm_apply_apply q).symm

/-! ### Step 1: maps -/

/-- Let `g` lead to the roots, and let `π` permute the roots. The map that follows `g` outside the
roots, and `π` on the roots. -/
def turn (g : U → U) (π : Equiv.Perm {x // g x = x}) (x : U) : U :=
  if h : g x = x then (π ⟨x, h⟩).1 else g x

lemma turn_root {g : U → U} (π : Equiv.Perm {x // g x = x}) (x : {x // g x = x}) :
    turn g π x.1 = (π x).1 := dite_eq_left x.2

lemma turn_other {g : U → U} (π : Equiv.Perm {x // g x = x}) {x : U} (h : g x ≠ x) :
    turn g π x = g x := dite_eq_right h

/-- The points that come back to themselves are the roots. -/
lemma mem_periodic {g : U → U} (good : Good g) (π : Equiv.Perm {x // g x = x}) (x : U) :
    x ∈ periodicPts (turn g π) ↔ g x = x := by
  have semi : Semiconj (Subtype.val : {x // g x = x} → U) π (turn g π) := fun x =>
    (turn_root π x).symm
  constructor
  · refine good (fun x => x ∈ periodicPts (turn g π) → g x = x) (fun x hx _ => hx)
      (fun x hx ih h => ?_) x
    have e := turn_other π hx
    have r : g (g x) = g x := ih (e ▸ (bijOn_periodicPts _).mapsTo h)
    obtain ⟨n, hn, h⟩ := mem_periodicPts.mp h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h : (turn g π)^[n + 1] x = x := h
    rw [iterate_succ_apply, e, ← (semi.iterate_right n) ⟨g x, r⟩] at h
    exact h ▸ (π^[n] ⟨g x, r⟩).2
  · intro h
    obtain ⟨n, hn, k⟩ := π.injective.mem_periodicPts ⟨x, h⟩
    exact ⟨n, hn, k.map semi⟩

/-- Follow `f` up to the first point of `Z`, and stop there. -/
def stop (f : U → U) (x : U) : U := if x ∈ periodicPts f then x else f x

lemma stop_root (f : U → U) (x : U) : stop f x = x ↔ x ∈ periodicPts f := by
  by_cases h : x ∈ periodicPts f
  · simp [stop, h]
  · simp only [stop, h, ite_false, iff_false]
    exact fun e => h ⟨1, one_pos, e⟩

lemma stop_good (f : U → U) : Good (stop f) := by
  intro P base step x
  obtain ⟨i, hi⟩ := Graphs.Joyal.eventual f x
  induction i generalizing x with
  | zero => exact base x ((stop_root f x).mpr hi)
  | succ i ih =>
    by_cases h : x ∈ periodicPts f
    · exact base x ((stop_root f x).mpr h)
    · refine step x (mt (stop_root f x).mp h) (ih _ ?_)
      rwa [stop, ite_eq_right h, ← iterate_succ_apply]

/-- `f` permutes `Z`. -/
def onPeriodic (f : U → U) : Equiv.Perm {x // stop f x = x} :=
  ((Equiv.subtypeEquivRight (stop_root f)).trans (bijOn_periodicPts f).equiv).trans
    (Equiv.subtypeEquivRight (stop_root f)).symm

lemma turn_stop (f : U → U) : turn (stop f) (onPeriodic f) = f := by
  funext x
  by_cases h : stop f x = x
  · exact turn_root (onPeriodic f) ⟨x, h⟩
  · rw [turn_other _ h, stop, ite_eq_right (mt (stop_root f x).mpr h)]

/-- `M` consists of the forests with a permutation of the roots. -/
def mapsIso : Iso (onRoots (plus perms)) selfMaps :=
  .ofBijective (fun U _ t => ⟨turn t.1.1 t.2.1, t.2.2.map Subtype.val⟩)
    (fun {U V} _ _ σ t => by
      obtain ⟨⟨g, good⟩, ⟨π, ne⟩⟩ := t
      refine Subtype.ext (funext fun y => ?_)
      obtain ⟨x, rfl⟩ := σ.surjective y
      change turn (σ ∘ g ∘ σ.symm) (((moveRoots σ g).symm.trans π).trans (moveRoots σ g)) (σ x) =
        σ (turn g π (σ.symm (σ x)))
      rw [σ.symm_apply_apply]
      by_cases h : g x = x
      · rw [turn_root π ⟨x, h⟩]
        refine (turn_root _ (moveRoots σ g ⟨x, h⟩)).trans ?_
        exact congrArg (fun z => σ (Equiv.toFun π z).1) ((moveRoots σ g).symm_apply_apply ⟨x, h⟩)
      · rw [turn_other π h, turn_other]
        · simp
        · simpa using h)
    fun U _ => by
      constructor
      · rintro ⟨⟨g, good, _⟩, ⟨π, ne⟩⟩ ⟨⟨k, good', _⟩, ⟨ρ, ne'⟩⟩ h
        have h : turn g π = turn k ρ := congrArg Subtype.val h
        have fix (x : U) : g x = x ↔ k x = x := by
          rw [← mem_periodic good π, h, mem_periodic good' ρ]
        obtain rfl : g = k := funext fun x => by
          by_cases e : g x = x
          · exact e.trans ((fix x).mp e).symm
          · exact (turn_other π e).symm.trans ((congrFun h x).trans (turn_other ρ (mt (fix x).mpr e)))
        obtain rfl : π = ρ := Equiv.ext fun x => Subtype.ext
          ((turn_root π x).symm.trans ((congrFun h x.1).trans (turn_root ρ x)))
        rfl
      · rintro ⟨f, ne⟩
        have : Nonempty {x // stop f x = x} := by
          obtain ⟨x⟩ := ne
          obtain ⟨i, hi⟩ := Graphs.Joyal.eventual f x
          exact ⟨⟨_, (stop_root f _).mpr hi⟩⟩
        exact ⟨⟨⟨stop f, stop_good f, trivial⟩, ⟨onPeriodic f, this⟩⟩, Subtype.ext (turn_stop f)⟩

/-! ### Step 2: trees with head and tail -/

/-- `y` lies on the way that begins at `x`. -/
def Reach (g : U → U) (x y : U) : Prop := ∃ k : ℕ, g^[k] x = y

lemma Reach.trans {g : U → U} {x y z : U} : Reach g x y → Reach g y z → Reach g x z := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨j + i, iterate_add_apply _ _ _ _⟩

lemma reach_total {g : U → U} {a x y : U} : Reach g a x → Reach g a y → Reach g x y ∨ Reach g y x := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩
  rcases le_total i j with h | h
  · exact .inl ⟨j - i, by rw [← iterate_add_apply, Nat.sub_add_cancel h]⟩
  · exact .inr ⟨i - j, by rw [← iterate_add_apply, Nat.sub_add_cancel h]⟩

/-- There is no way back. -/
lemma reach_antisymm {g : U → U} (good : Good g) {x y : U} (h : Reach g x y) (k : Reach g y x) :
    x = y := by
  have key : ∀ x, x ∈ periodicPts g → g x = x := by
    refine good _ (fun x hx _ => hx) fun x hx ih h => ?_
    have r : g (g x) = g x := ih ((bijOn_periodicPts _).mapsTo h)
    obtain ⟨n, hn, h⟩ := mem_periodicPts.mp h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h : g^[n + 1] x = x := h
    rwa [iterate_succ_apply, iterate_fixed r] at h
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, h⟩ := k
  rw [← iterate_add_apply] at h
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · exact (iterate_fixed (key x ⟨j + i, by omega, h⟩) i).symm

lemma reach_root {g : U → U} {o : U} (h : OneRoot g o) : ∀ x, Reach g x o :=
  h.1 _ (fun x hx => ⟨0, (h.2 x).mp hx⟩) fun _ _ ih => .trans ⟨1, rfl⟩ ih

lemma reach_conj (σ : U ≃ V) (g : U → U) (x y : U) :
    Reach (σ ∘ g ∘ σ.symm) (σ x) (σ y) ↔ Reach g x y := by
  refine exists_congr fun k => ?_
  have : Semiconj σ g (σ ∘ g ∘ σ.symm) := fun x => by simp
  rw [← this.iterate_right k x, σ.apply_eq_iff_eq]

/-- Remove the edges of the path from the head `a` to the root: its vertices become roots. -/
def cut (g : U → U) (a x : U) : U := if Reach g a x then x else g x

lemma cut_root {g : U → U} {o : U} (h : OneRoot g o) (a x : U) : cut g a x = x ↔ Reach g a x := by
  by_cases r : Reach g a x
  · simp [cut, r]
  · simp only [cut, r, ite_false, iff_false]
    exact fun e => r ((h.2 x).mp e ▸ reach_root h a)

lemma cut_good {g : U → U} {o : U} (h : OneRoot g o) (a : U) : Good (cut g a) := by
  intro P base step
  refine h.1 P (fun x hx => base x ?_) fun x hx ih => ?_
  · rw [cut_root h, (h.2 x).mp hx]; exact reach_root h a
  · by_cases r : Reach g a x
    · exact base x ((cut_root h a x).mpr r)
    · exact step x (mt (cut_root h a x).mp r) (by rwa [cut, ite_eq_right r])

/-- The graph that is left has the edges of the tree that do not join two vertices of the path. -/
lemma cut_edges (g : U → U) (a x y : U) : (tree (cut g a)).Adj x y ↔
    (tree g).Adj x y ∧ ¬ (Reach g a x ∧ Reach g a y) := by
  have next {x y : U} (h : g x = y) (r : Reach g a x) : Reach g a y := r.trans ⟨1, h⟩
  simp only [tree_adj, cut]
  by_cases hx : Reach g a x <;> by_cases hy : Reach g a y <;> simp only [hx, hy, ite_true, ite_false]
  · grind
  · have : g x ≠ y := fun e => hy (next e hx)
    grind
  · have : g y ≠ x := fun e => hx (next e hy)
    grind
  · grind

/-- The path orders its vertices. -/
def along {g : U → U} {o : U} (h : OneRoot g o) (a : U) : orders.Str {x // cut g a x = x} :=
  ⟨fun x y => x ≠ y ∧ Reach g x.1 y.1,
    { trichotomous := fun x y h₁ h₂ => by
        by_contra ne
        rcases reach_total ((cut_root h a _).mp x.2) ((cut_root h a _).mp y.2) with r | r
        · exact h₁ ⟨ne, r⟩
        · exact h₂ ⟨Ne.symm ne, r⟩
      irrefl := fun _ h => h.1 rfl
      trans := fun x y z h₁ h₂ => ⟨fun e => h₁.1 (Subtype.ext
        (reach_antisymm h.1 h₁.2 (e ▸ h₂.2))), h₁.2.trans h₂.2⟩ }⟩

/-- A rooted tree and another marked vertex, the head. The root is the tail. -/
def trails : Joyal where
  Str U _ := maps.Str U × U
  map σ t := (maps.map σ t.1, σ t.2)
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

def trailsIso : Iso trails headTail where
  app U _ := ((mapsRooted.app U).prodCongr (Equiv.refl U)).trans
    ⟨fun t => ⟨(t.1.1.1, t.2, t.1.1.2), t.1.2⟩, fun t => (⟨(t.1.1, t.1.2.2), t.2⟩, t.1.2.1),
      fun _ => rfl, fun _ => rfl⟩
  nat σ t := by
    have h := mapsRooted.nat σ t.1
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · exact congrArg (fun z => z.1.1) h
    · exact congrArg (fun z => z.1.2) h

lemma onRoots_ext {s t : (onRoots (plus orders)).Str U} (h : s.1.1 = t.1.1)
    (h₂ : ∀ x y hx hy hx' hy', s.2.1.1 ⟨x, hx⟩ ⟨y, hy⟩ ↔ t.2.1.1 ⟨x, hx'⟩ ⟨y, hy'⟩) : s = t := by
  obtain ⟨⟨g, good⟩, ⟨⟨r, hr⟩, ne⟩⟩ := s
  obtain ⟨⟨k, good'⟩, ⟨⟨r', hr'⟩, ne'⟩⟩ := t
  obtain rfl : g = k := h
  obtain rfl : r = r' := funext₂ fun x y => propext (h₂ _ _ x.2 y.2 x.2 y.2)
  rfl

/-- Remove the path, and keep the order of its vertices. -/
def split (t : trails.Str U) : (onRoots (plus orders)).Str U :=
  ⟨⟨cut t.1.1 t.2, cut_good (top_spec t.1) t.2, trivial⟩, ⟨along (top_spec t.1) t.2,
    ⟨⟨t.2, (cut_root (top_spec t.1) _ _).mpr ⟨0, rfl⟩⟩⟩⟩⟩

lemma split_injective : Injective (split : trails.Str U → _) := by
  rintro ⟨⟨g, hg⟩, a⟩ ⟨⟨k, hk⟩, b⟩ h
  obtain ⟨o, ho⟩ := hg
  obtain ⟨p, hp⟩ := hk
  have e : cut g a = cut k b := congrArg (fun t => t.1.1) h
  have fix (x : U) : Reach g a x ↔ Reach k b x := by
    rw [← cut_root ho, e, cut_root hp]
  have ord (x y : U) (hx : Reach g a x) (hy : Reach g a y) (ne : x ≠ y) :
      Reach g x y ↔ Reach k x y := by
    have aux : ∀ {s t : (onRoots (plus orders)).Str U} (_ : s = t) (hx hy hx' hy'),
        s.2.1.1 ⟨x, hx⟩ ⟨y, hy⟩ ↔ t.2.1.1 ⟨x, hx'⟩ ⟨y, hy'⟩ := by rintro s _ rfl _ _ _ _; rfl
    have := aux h ((cut_root ho a x).mpr hx) ((cut_root ho a y).mpr hy)
      ((cut_root hp b x).mpr ((fix x).mp hx)) ((cut_root hp b y).mpr ((fix y).mp hy))
    have ne' {S : U → Prop} (hx : S x) (hy : S y) : (⟨x, hx⟩ : {x // S x}) ≠ ⟨y, hy⟩ :=
      fun e => ne (congrArg Subtype.val e)
    exact ⟨fun r => (this.mp ⟨ne' _ _, r⟩).2, fun r => (this.mpr ⟨ne' _ _, r⟩).2⟩
  have hab : a = b := by
    by_contra ne
    have ra : Reach g a a := ⟨0, rfl⟩
    have rb : Reach k b b := ⟨0, rfl⟩
    have r := (ord a b ra ((fix b).mpr rb) ne).mp ((fix b).mpr rb)
    exact ne (reach_antisymm hp.1 r ((fix a).mp ra))
  subst hab
  have step (x : U) (hx : Reach g a x) : g x = k x := by
    have hx' := (fix x).mp hx
    have h₁ : Reach g a (g x) := hx.trans ⟨1, rfl⟩
    have h₂ : Reach k a (k x) := hx'.trans ⟨1, rfl⟩
    by_cases e₁ : g x = x
    · by_contra ne
      have ne' : x ≠ k x := fun e => ne (e₁.trans e)
      have r := (ord x (k x) hx ((fix _).mpr h₂) ne').mpr ⟨1, rfl⟩
      obtain ⟨n, hn⟩ := r
      exact ne' ((iterate_fixed e₁ n).symm.trans hn)
    · have r := (ord x (g x) hx h₁ (Ne.symm e₁)).mp ⟨1, rfl⟩
      have e₂ : k x ≠ x := fun e₂ => by
        obtain ⟨n, hn⟩ := r
        exact e₁ (hn.symm.trans (iterate_fixed e₂ n))
      have r' := (ord x (k x) hx ((fix _).mpr h₂) (Ne.symm e₂)).mpr ⟨1, rfl⟩
      have next {q : U → U} {x y : U} (r : Reach q x y) (ne : y ≠ x) : Reach q (q x) y := by
        obtain ⟨n, hn⟩ := r
        cases n with
        | zero => exact absurd hn.symm ne
        | succ n => exact ⟨n, hn⟩
      by_contra ne
      have a₁ := next r' e₂
      have a₂ := (ord (g x) (k x) h₁ ((fix _).mpr h₂) ne).mp a₁
      exact ne (reach_antisymm hp.1 a₂ (next r e₁))
  obtain rfl : g = k := funext fun x => by
    by_cases hx : Reach g a x
    · exact step x hx
    · have := congrFun e x
      rwa [cut, cut, ite_eq_right hx, ite_eq_right (mt (fix x).mpr hx)] at this
  rfl

/-- Join the roots of ordered trees to a path. -/
lemma split_surjective : Surjective (split : trails.Str U → _) := by
  have := Fintype.ofFinite U
  rintro ⟨⟨g, good, _⟩, ⟨r, ne⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card {x // g x = x} = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  obtain ⟨v, hv⟩ := (Species.FalseEqualCounts.ofNumbering_bijective hm).2 r
  -- the marked vertices in their order; the last one is repeated
  let E (i : ℕ) : {x // g x = x} := v.symm ⟨min i m, by omega⟩
  have vE (i : ℕ) : (v (E i) : ℕ) = min i m := by simp [E]
  have Ev (x : {x // g x = x}) : E (v x) = x := by
    rw [← v.apply_eq_iff_eq, Fin.ext_iff, vE]; have := (v x).2; omega
  have Eeq {i j : ℕ} (h : min i m = min j m) : E i = E j := by
    rw [← v.apply_eq_iff_eq, Fin.ext_iff, vE, vE, h]
  let f (x : U) : U := if h : g x = x then (E (v ⟨x, h⟩ + 1)).1 else g x
  have fE (i : ℕ) : f (E i).1 = (E (i + 1)).1 := by
    refine (dite_eq_left (E i).2).trans (congrArg Subtype.val (Eeq ?_))
    change min ((v (E i) : ℕ) + 1) m = _
    rw [vE]; omega
  have fo {x : U} (h : g x ≠ x) : f x = g x := dite_eq_right h
  have iter (k i : ℕ) : f^[k] (E i).1 = (E (i + k)).1 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, fE, ih, Nat.add_right_comm, Nat.add_assoc]
  have last : f (E m).1 = (E m).1 := (fE m).trans (congrArg Subtype.val (Eeq (by omega)))
  have fixed (x : U) : f x = x ↔ x = (E m).1 := by
    refine ⟨fun h => ?_, fun h => h ▸ last⟩
    by_cases hx : g x = x
    · have e : E (v ⟨x, hx⟩ + 1) = ⟨x, hx⟩ := Subtype.ext ((dite_eq_left hx).symm.trans h)
      have := congrArg (fun z => (v z : ℕ)) e
      simp only [vE] at this
      have hlt := (v ⟨x, hx⟩).2
      refine (congrArg Subtype.val (Ev ⟨x, hx⟩)).symm.trans ?_
      exact congrArg Subtype.val (Eeq (by omega))
    · exact absurd ((fo hx).symm.trans h) hx
  have one : OneRoot f (E m).1 := by
    refine ⟨fun P base step => ?_, fixed⟩
    have onPath (j : ℕ) : ∀ i, i + j = m → P (E i).1 := by
      induction j with
      | zero => rintro i rfl; exact base _ last
      | succ j ih =>
        intro i hi
        by_cases h : f (E i).1 = (E i).1
        · exact base _ h
        · exact step _ h (by rw [fE]; exact ih _ (by omega))
    have roots (x : {x // g x = x}) : P x.1 := by
      rw [← Ev x]
      exact onPath (m - v x) _ (by have := (v x).2; omega)
    refine good P (fun x hx => roots ⟨x, hx⟩) fun x hx ih => step x ?_ ?_
    · rwa [fo hx]
    · rwa [fo hx]
  have reach (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) : Reach f (E i).1 (E j).1 ↔ i ≤ j := by
    constructor
    · rintro ⟨k, hk⟩
      rw [iter] at hk
      have := congrArg (fun z => (v z : ℕ)) (Subtype.ext hk)
      simp only [vE] at this
      omega
    · intro h
      exact ⟨j - i, by rw [iter, Nat.add_sub_cancel' h]⟩
  have start (x : U) : Reach f (E 0).1 x ↔ g x = x := by
    constructor
    · rintro ⟨k, rfl⟩
      rw [iter]; exact (E _).2
    · intro h
      have := (reach 0 (v ⟨x, h⟩) (Nat.zero_le _) (by have := (v ⟨x, h⟩).2; omega)).mpr (Nat.zero_le _)
      rwa [Ev] at this
  refine ⟨(⟨f, _, one⟩, (E 0).1), onRoots_ext (funext fun x => ?_) fun x y hx hy hx' hy' => ?_⟩
  · change cut f (E 0).1 x = g x
    by_cases h : g x = x
    · rw [cut, ite_eq_left ((start x).mpr h), h]
    · rw [cut, ite_eq_right (mt (start x).mp h), fo h]
  · subst hv
    change (_ ≠ _ ∧ Reach f x y) ↔ v ⟨x, hx'⟩ < v ⟨y, hy'⟩
    have := reach (v ⟨x, hx'⟩) (v ⟨y, hy'⟩) (by have := (v ⟨x, hx'⟩).2; omega)
      (by have := (v ⟨y, hy'⟩).2; omega)
    rw [Ev, Ev] at this
    rw [this, Fin.lt_def, lt_iff_le_and_ne, and_comm]
    refine and_congr_right fun _ => not_congr ?_
    rw [← Fin.ext_iff, v.apply_eq_iff_eq]
    exact ⟨fun e => Subtype.ext (Subtype.mk.inj e), fun e => Subtype.ext (Subtype.mk.inj e)⟩

/-- `W` consists of the forests with a linear order of the roots. -/
def pathIso : Iso trails (onRoots (plus orders)) :=
  .ofBijective (fun U _ => split)
    (fun {U V} _ _ σ t => by
      refine onRoots_ext (funext fun y => ?_) fun x y hx hy hx' hy' => ?_
      · obtain ⟨x, rfl⟩ := σ.surjective y
        change cut (σ ∘ t.1.1 ∘ σ.symm) (σ t.2) (σ x) = σ (cut t.1.1 t.2 (σ.symm (σ x)))
        rw [σ.symm_apply_apply, cut, cut, reach_conj]
        split_ifs <;> simp
      · obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨y, rfl⟩ := σ.surjective y
        change ((⟨σ x, hx⟩ : {z // cut (σ ∘ t.1.1 ∘ σ.symm) (σ t.2) z = z}) ≠ ⟨σ y, hy⟩ ∧ Reach (σ ∘ t.1.1 ∘ σ.symm) (σ x) (σ y)) ↔
          ((moveRoots σ _).symm ⟨σ x, hx'⟩ ≠ (moveRoots σ _).symm ⟨σ y, hy'⟩ ∧
            Reach t.1.1 (σ.symm (σ x)) (σ.symm (σ y)))
        rw [reach_conj, σ.symm_apply_apply, σ.symm_apply_apply, (moveRoots σ _).symm.injective.ne_iff]
        exact and_congr_left fun _ => not_congr
          ⟨fun e => Subtype.ext (Subtype.mk.inj e), fun e => Subtype.ext (Subtype.mk.inj e)⟩)
    fun U _ => ⟨split_injective, split_surjective⟩

/-! ### The theorem -/

/-- Step 1: `M ≅ S ∘ A`. -/
def selfMapsIso : Iso selfMaps (comp (plus perms) rooted) :=
  (mapsIso.symm.trans (compOnRoots _).symm).trans (Species.Dissymmetry.compRight _ mapsRooted)

/-- Step 2: `W ≅ L ∘ A`. -/
def headTailIso : Iso headTail (comp (plus orders) rooted) :=
  ((trailsIso.symm.trans pathIso).trans (compOnRoots _).symm).trans
    (Species.Dissymmetry.compRight _ mapsRooted)

/-- Step 3: there are as many linear orders as permutations of the blocks of each partition. -/
lemma equal_counts (U : Type) [Finite U] : Nat.card ((comp (plus orders) rooted).Str U) =
    Nat.card ((comp (plus perms) rooted).Str U) := by
  have e (Q : Type) [Finite Q] : Nonempty ((plus orders).Str Q ≃ (plus perms).Str Q) := by
    obtain ⟨e⟩ := Finite.card_eq.mp (((orders.card_str Q).trans
      ((Species.FalseEqualCounts.count_orders _).trans
        (Species.FalseEqualCounts.count_perms _).symm)).trans (perms.card_str Q).symm)
    exact ⟨e.subtypeEquiv fun _ => Iff.rfl⟩
  exact Nat.card_congr (Equiv.sigmaCongrRight fun s => (e (Quotient s)).some.prodCongr (Equiv.refl _))

/-- Step 4: the tree of the identity would have a head that every permutation fixes. -/
lemma no_rule (U : Type) [Finite U] (hU : 2 ≤ Nat.card U) (Φ : selfMaps.Str U → headTail.Str U) :
    ¬ ∀ (σ : Equiv.Perm U) (f : selfMaps.Str U), Φ (selfMaps.map σ f) = headTail.map σ (Φ f) := by
  intro h
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp hU
  let one : selfMaps.Str U := ⟨id, inferInstance⟩
  have fixed (σ : Equiv.Perm U) : σ (Φ one).1.2.1 = (Φ one).1.2.1 := by
    have e : selfMaps.map σ one = one := Subtype.ext (funext fun x => σ.apply_symm_apply x)
    have := h σ one
    rw [e] at this
    exact (congrArg (fun t => t.1.2.1) this).symm
  obtain ⟨y, hy⟩ := exists_ne (Φ one).1.2.1
  exact hy ((Equiv.swap_apply_left _ y).symm.trans (fixed (Equiv.swap _ y)))

/-- **comb.series.pointings.proof.** (a) The species `M` of maps is `S ∘ A`, and the species `W` of
trees with head and tail is `L ∘ A`, where `A` is the species `rooted` of trees with a marked vertex,
and `S = plus perms` and `L = plus orders` have no structure on `∅`. So both have `n^n` structures
on a set with `n ≥ 1` elements. (b) If `U` has at least two elements, no map from `M[U]` to `W[U]`
commutes with all permutations of `U`. In particular the two species are not isomorphic. -/
theorem pointings :
    (Nonempty (Iso selfMaps (comp (plus perms) rooted)) ∧
      Nonempty (Iso headTail (comp (plus orders) rooted)) ∧
      ∀ (U : Type) [Finite U], 1 ≤ Nat.card U →
        Nat.card (headTail.Str U) = Nat.card (selfMaps.Str U) ∧
        Nat.card (selfMaps.Str U) = Nat.card U ^ Nat.card U) ∧
    (∀ (U : Type) [Finite U], 2 ≤ Nat.card U → ¬ ∃ Φ : selfMaps.Str U → headTail.Str U,
      ∀ (σ : Equiv.Perm U) (f : selfMaps.Str U), Φ (selfMaps.map σ f) = headTail.map σ (Φ f)) ∧
    IsEmpty (Iso selfMaps headTail) := by
  refine ⟨⟨⟨selfMapsIso⟩, ⟨headTailIso⟩, fun U _ hU => ⟨?_, ?_⟩⟩,
    fun U _ hU ⟨Φ, h⟩ => no_rule U hU Φ h, ⟨fun e => ?_⟩⟩
  · exact (Nat.card_congr (headTailIso.app U)).trans
      ((equal_counts U).trans (Nat.card_congr (selfMapsIso.app U)).symm)
  · have : Nonempty U := (Nat.card_pos_iff.mp hU).1
    have e : selfMaps.Str U ≃ (U → U) := ⟨Subtype.val, fun f => ⟨f, this⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_fun]
  · exact no_rule (Fin 2) (by simp) (e.app (Fin 2)) fun σ f => e.nat σ f

end
end Arche.Lessons.Next.N7Series.Pointings
