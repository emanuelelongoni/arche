import Mathlib

namespace Arche.Lessons.Colourings.Vizing

open Finset
variable {V C : Type*} [DecidableEq V]

-- V indexes the neighbours of the hub. B records colours on non-hub edges.
def legal (B : V → C → Prop) (f : V → Option C) :=
  (∀ x y c, f x = some c → f y = some c → x = y) ∧
  ∀ x c, f x = some c → ¬ B x c

def missing (f : V → Option C) (d : C) := ∀ x, f x ≠ some d

inductive Fan (B : V → C → Prop) (f : V → Option C) : Finset V → V → Prop
  | start (x) (h : f x = none) : Fan B f {x} x
  | next {s x y c} (p : Fan B f s x) (new : y ∉ s) (edge : f y = some c)
      (free : ¬ B x c) : Fan B f (insert y s) y

variable {B : V → C → Prop} {f : V → Option C} {s : Finset V} {x : V}

lemma last_mem (p : Fan B f s x) : x ∈ s := by cases p <;> simp

/-- comb.chromatic.vizing.proof, step 1. Move the hole one spoke at a time. -/
theorem moveHole (ok : legal B f) (p : Fan B f s x) :
    ∃ g, legal B g ∧ g x = none ∧ (∀ y ∉ s, g y = f y) ∧
      (∀ y, g y = none → y = x ∨ (f y = none ∧ y ∉ s)) ∧
      ∀ d, missing f d → missing g d := by
  induction p with
  | start x h => exact ⟨f,ok,h,fun _ _ => rfl,fun y e => by by_cases ey : y = x <;> simp [ey,e],fun _ h => h⟩
  | @next s x y c p new edge free ih =>
    obtain ⟨g,hg,hole,out,holes,miss⟩ := ih
    have gy := (out y new).trans edge
    let τ := Equiv.swap x y
    have tx : τ x = y := Equiv.swap_apply_left _ _
    have ty : τ y = x := Equiv.swap_apply_right _ _
    refine ⟨g ∘ τ, ⟨fun a b d ha hb => τ.injective (hg.1 _ _ d ha hb), ?_⟩,
      by simp [ty,hole], ?_, ?_, fun d h z => miss d h (τ z)⟩
    · intro z d e
      change g (τ z) = some d at e
      by_cases zx : z = x
      · subst z
        rw [tx,gy] at e
        exact Option.some.inj e ▸ free
      by_cases zy : z = y
      · subst z
        simp [ty,hole] at e
      rw [show τ z = z from Equiv.swap_apply_of_ne_of_ne zx zy] at e
      exact hg.2 z d e
    · intro z hz
      simp only [mem_insert,not_or] at hz
      have zx : z ≠ x := fun e => hz.2 (e.symm ▸ last_mem p)
      exact (congrArg g (Equiv.swap_apply_of_ne_of_ne zx hz.1)).trans (out z hz.2)
    · intro z e
      by_cases zy : z = y
      · exact Or.inl zy
      by_cases zx : z = x
      · subst z
        simp [tx,gy] at e
      change g (τ z) = none at e
      rw [show τ z = z from Equiv.swap_apply_of_ne_of_ne zx zy] at e
      obtain ⟨orig,hz⟩ := (holes z e).resolve_left zx
      exact Or.inr ⟨orig,by simp [zy,hz]⟩

/-- comb.chromatic.vizing.proof, step 1. Fill the final hole. -/
theorem fill (ok : legal B f) (p : Fan B f s x) (d : C)
    (hub : missing f d) (tip : ¬ B x d) :
    ∃ g, legal B g ∧ ∀ y, g y = none → f y = none ∧ y ∉ s := by
  obtain ⟨g,hg,hole,_,holes,miss⟩ := moveHole ok p
  refine ⟨Function.update g x (some d), ⟨?_,?_⟩,?_⟩
  · intro a b c ha hb
    by_cases ax : a = x <;> by_cases bx : b = x <;>
      simp [ax,bx] at ha hb ⊢
    · exact False.elim (miss d hub b (by simpa [ha] using hb))
    · exact False.elim (miss d hub a (by simpa [hb] using ha))
    · exact hg.1 _ _ _ ha hb
  · intro a c h
    by_cases ax : a = x
    · simp [ax] at h
      simpa [ax,← h] using tip
    · rw [Function.update_of_ne ax] at h
      exact hg.2 _ _ h
  · intro y h
    by_cases yx : y = x
    · simp [yx] at h
    rw [Function.update_of_ne yx] at h
    exact (holes y h).resolve_left yx


/-- comb.chromatic.vizing.proof, steps 1–2. A longest fan cannot be extended. -/
theorem longest [Fintype V] (v : V) (hole : f v = none) (B : V → C → Prop) :
    ∃ s x, Fan B f s x ∧ ∀ y d, f y = some d → ¬ B x d → y ∈ s := by
  classical
  let A := univ.filter (fun t : Finset V => ∃ z, Fan B f t z)
  have h : {v} ∈ A := mem_filter.mpr ⟨mem_univ _,v,.start v hole⟩
  obtain ⟨s,hs,maximal⟩ := exists_max_image A Finset.card ⟨_,h⟩
  obtain ⟨x,p⟩ := (mem_filter.mp hs).2
  refine ⟨s,x,p,?_⟩
  intro y d edge free
  by_contra new
  have le := maximal (insert y s) (mem_filter.mpr ⟨mem_univ _,y,.next p new edge free⟩)
  simp [card_insert_of_notMem new] at le

variable [DecidableEq C]

def changed (c d : C) (f : V → Option C) (y : V) :=
  (f y).map (Equiv.swap c d)

open scoped Classical in
noncomputable def blocked (B : V → C → Prop) (W : Set V) (c d : C) (y : V) (a : C) :=
  if _ : y ∈ W then B y (Equiv.swap c d a) else B y a


/-- comb.chromatic.vizing.proof, steps 2–4. Either a prefix can be
filled outside the path or the entire fan survives the exchange. -/
theorem transport (legalF : legal B f) (p : Fan B f s x) (c d : C) (hub : missing f c)
    (W : Set V) :
    (∃ t y, Fan (blocked B W c d) (changed c d f) t y ∧
      y ∉ W ∧ ¬ B y d) ∨
    (Fan (blocked B W c d) (changed c d f) s x ∧
      (∀ y ∈ s, f y ≠ some d) ∨
     Fan (blocked B W c d) (changed c d f) s x ∧
      ∃ z ∈ s, z ≠ x ∧ z ∈ W ∧ f z ≠ some d ∧ ¬ B z d) := by
  classical
  induction p with
  | start v h =>
    exact Or.inr (Or.inl ⟨.start v (by simp [changed,h]),by simp [h]⟩)
  | @next t z y a q new edge free ih =>
    rcases ih with done | kept
    · exact Or.inl done
    have old := kept.elim And.left And.left
    have neq : a ≠ c := fun e => hub y (e ▸ edge)
    by_cases ad : a = d
    · subst a
      by_cases zw : z ∈ W
      · have next := Fan.next old new
          (show changed c d f y = some c by simp [changed,edge])
          (by simp [blocked,zw,free])
        exact Or.inr (Or.inr ⟨next,z,mem_insert_of_mem (last_mem q),
          fun e => new (e ▸ last_mem q),zw,fun h => new ((legalF.1 z y d h edge) ▸ last_mem q),free⟩)
      · exact Or.inl ⟨t,z,old,zw,free⟩
    have fixed : Equiv.swap c d a = a := Equiv.swap_apply_of_ne_of_ne neq ad
    have next := Fan.next old new
      (show changed c d f y = some a by simp [changed,edge,fixed])
      (by unfold blocked; split <;> simp [fixed,free])
    rcases kept with ⟨_,avoid⟩ | ⟨_,w,hw,_,ww,wd⟩
    · right
      left
      refine ⟨next,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simp [edge,ad]
      · exact avoid b hb
    · exact Or.inr (Or.inr ⟨next,w,mem_insert_of_mem hw,fun e => new (e ▸ hw),ww,wd⟩)


/-- comb.chromatic.vizing.proof, the two endpoint cases. Assumes the
path exchange is legal and at most one deficient tip lies on it. -/
theorem afterExchange (legalF : legal B f) (p : Fan B f s x) (c d : C)
    (hub : missing f c) (tip : ¬ B x d) (noD : f x ≠ some d) (repeatEdge : ∃ y ∈ s, f y = some d)
    (uniqueHole : ∀ a b, f a = none → f b = none → a = b)
    (W : Set V) (endpoint : ∀ a ∈ W, ∀ b ∈ W, f a ≠ some d → f b ≠ some d → ¬ B a d → ¬ B b d → a = b)
    (ok : legal (blocked B W c d) (changed c d f)) :
    ∃ g, legal (blocked B W c d) g ∧ ∀ y, g y ≠ none := by
  classical
  have fresh : missing (changed c d f) d := by
    intro y
    cases e : f y with
    | none => simp [changed,e]
    | some a =>
      have ac : a ≠ c := fun h => hub y (h ▸ e)
      have ne : Equiv.swap c d a ≠ d := by
        intro h
        exact ac ((Equiv.swap c d).injective (h.trans (Equiv.swap_apply_left c d).symm))
      simp [changed,e,ne]
  have close : ∀ t y, Fan (blocked B W c d) (changed c d f) t y →
      y ∉ W → ¬ B y d → ∃ g, legal (blocked B W c d) g ∧ ∀ z, g z ≠ none := by
    intro t y q out free
    obtain ⟨g,hg,h⟩ := fill ok q d fresh (by simp [blocked,out,free])
    refine ⟨g,hg,?_⟩
    intro z hz
    obtain ⟨orig,notin⟩ := h z hz
    have e : f z = none := by simpa [changed] using orig
    exact notin (by
      clear h notin out free
      induction q with
      | start a ha =>
        have eq : f a = none := by simpa [changed] using ha
        simp [uniqueHole z a e eq]
      | next _ _ _ _ ih => exact mem_insert_of_mem ih)
  rcases transport legalF p c d hub W with ⟨t,y,q,out,free⟩ | ⟨_,avoid⟩ | ⟨q,z,_,ne,zw,zf,zd⟩
  · exact close t y q out free
  · obtain ⟨y,hy,e⟩ := repeatEdge
    exact False.elim (avoid y hy e)
  · exact close s x q (fun xw => ne (endpoint z zw x xw zf noD zd tip)) tip

-- A partial edge colouring, with none on uncoloured pairs.
structure Proper (F : V → V → Option C) : Prop where
  sym : ∀ a b, F a b = F b a
  loop : ∀ a, F a a = none
  inj : ∀ a b e i, F a b = some i → F a e = some i → b = e

variable [Fintype V] {F : V → V → Option C}

def link (F : V → V → Option C) (c d : C) (a b : V) :=
  F a b = some c ∨ F a b = some d

omit [DecidableEq C] in
/-- comb.chromatic.vizing.proof, step 3. Extend the path from the hub.
Every internal vertex already has both colours on the path. -/
theorem path (h : Proper F) (u : V) (c d : C) (hc : missing (F u) c)
    (start : ∃ v, F u v = some d) :
    ∃ W : Set V, u ∈ W ∧ (∀ a ∈ W, ∀ b, link F c d a b → b ∈ W) ∧
      ∀ a ∈ W, ∀ b ∈ W, missing (F a) d → missing (F b) d → a = b := by
  classical
  obtain ⟨v,hv⟩ := start
  have vu : v ≠ u := by rintro rfl; simp [h.loop] at hv
  let full (S : Finset V) (a : V) := ∀ i, i = c ∨ i = d → ∃ b ∈ S, F a b = some i
  suffices grow : ∀ S : Finset V, u ∈ S → v ∈ S → ∀ x ∈ S, x ≠ u →
      (∃ z ∈ S, link F c d x z) → (∀ a ∈ S, a ≠ u → a ≠ x → full S a) →
      ∃ W : Set V, u ∈ W ∧ (∀ a ∈ W, ∀ b, link F c d a b → b ∈ W) ∧
        ∀ a ∈ W, ∀ b ∈ W, missing (F a) d → missing (F b) d → a = b by
    exact grow {u,v} (by simp) (by simp) v (by simp) vu
      ⟨u,by simp,.inr ((h.sym v u).trans hv)⟩ (by simp_all)
  intro S
  apply Finset.strongDownwardInduction (n := Fintype.card V) _ S (card_le_univ S)
  · intro S ih _ hu hv' x hx xu prev sat
    by_cases more : ∃ y, y ∉ S ∧ link F c d x y
    · obtain ⟨y,new,xy⟩ := more
      obtain ⟨z,hz,xz⟩ := prev
      have diff : y ≠ z := fun e => new (e.symm ▸ hz)
      apply ih (card_le_univ (insert y S)) (ssubset_insert new) (mem_insert_of_mem hu)
        (mem_insert_of_mem hv') y (by simp) (fun e => new (e.symm ▸ hu))
        ⟨x,mem_insert_of_mem hx,by unfold link; rw [h.sym y x]; exact xy⟩
      intro a ha au ay i hi
      by_cases ax : a = x
      · subst a
        have hy : y ∈ insert y S := by simp
        have hz' : z ∈ insert y S := mem_insert_of_mem hz
        rcases xy with yc | yd <;> rcases xz with zc | zd
        · exact (diff (h.inj _ _ _ _ yc zc)).elim
        · rcases hi with rfl | rfl
          · exact ⟨y,hy,yc⟩
          · exact ⟨z,hz',zd⟩
        · rcases hi with rfl | rfl
          · exact ⟨z,hz',zc⟩
          · exact ⟨y,hy,yd⟩
        · exact (diff (h.inj _ _ _ _ yd zd)).elim
      obtain ⟨b,hb,e⟩ := sat a ((mem_insert.mp ha).resolve_left ay) au ax i hi
      exact ⟨b,mem_insert_of_mem hb,e⟩
    have only (a) (ha : a ∈ S) (m : missing (F a) d) : a = x := by
      by_contra ax
      have au : a ≠ u := by rintro rfl; exact m v hv
      obtain ⟨b,_,e⟩ := sat a ha au ax d (.inr rfl)
      exact m b e
    refine ⟨↑S,hu,?_,fun a ha b hb ma mb => (only a ha ma).trans (only b hb mb).symm⟩
    intro a ha b ab
    by_cases ax : a = x
    · subst a
      exact Classical.byContradiction fun out => more ⟨b,out,ab⟩
    by_cases au : a = u
    · subst a
      exact (h.inj _ _ _ _ hv (ab.resolve_left (hc b))) ▸ hv'
    obtain ⟨i,hi,e⟩ : ∃ i, (i = c ∨ i = d) ∧ F a b = some i := by
      rcases ab with e | e
      · exact ⟨c,.inl rfl,e⟩
      · exact ⟨d,.inr rfl,e⟩
    obtain ⟨z,hz,ez⟩ := sat a ha au ax i hi
    exact (h.inj _ _ _ _ ez e) ▸ hz
open SimpleGraph
open scoped Classical

def Covers (G : SimpleGraph V) (F : V → V → Option C) :=
  ∀ a b, F a b ≠ none ↔ G.Adj a b

variable {G : SimpleGraph V} {u : V}

def other (F : V → V → Option C) (u : V) (x : V) (i : C) :=
  ∃ y, y ≠ u ∧ F x y = some i

abbrev Spoke (G : SimpleGraph V) (u : V) := {x // G.Adj u x}

def ready (G : SimpleGraph V) (u : V) (F : V → V → Option C) :=
  legal (fun (x : Spoke G u) i => other F u x i) (fun x => F u x)

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
lemma prepare (h : Proper F) : ready G u F := by
  refine ⟨fun x y i a b => Subtype.ext (h.inj _ _ _ _ a b),?_⟩
  rintro x i e ⟨y,ne,ey⟩
  exact ne (h.inj _ _ _ _ ey ((h.sym _ _).trans e))

omit [Fintype V] [DecidableEq C] in
lemma install (h : Proper F) (cover : ∀ a b, a ≠ u → b ≠ u → (F a b ≠ none ↔ G.Adj a b))
    (g : Spoke G u → Option C) (ok : legal (fun x i => other F u x.val i) g)
    (all : ∀ x, g x ≠ none) : ∃ K : V → V → Option C, Proper K ∧ Covers G K := by
  let row := fun a => if e : G.Adj u a then g ⟨a,e⟩ else none
  let K := fun a b => if a = u then row b else if b = u then row a else F a b
  have sym (a b) : K a b = K b a := by
    unfold K
    split_ifs <;> first | rfl | exact h.sym _ _ | simp_all
  have read (a i) (e : row a = some i) : ∃ ha, g ⟨a,ha⟩ = some i := by
    unfold row at e
    split at e
    · exact ⟨_,e⟩
    · contradiction
  have avoid (a b i) (bu : b ≠ u) (e : row a = some i) (eb : F a b = some i) : False := by
    obtain ⟨ha,ea⟩ := read a i e
    exact ok.2 _ _ ea ⟨b,bu,eb⟩
  refine ⟨K,⟨sym,fun a => by by_cases e : a = u <;> simp [K,e,row,h.loop],?_⟩,?_⟩
  · intro a b z i eb ez
    by_cases au : a = u
    · subst a
      simp only [K,ite_true] at eb ez
      obtain ⟨_,b'⟩ := read b i eb
      obtain ⟨_,z'⟩ := read z i ez
      exact congrArg Subtype.val (ok.1 _ _ _ b' z')
    by_cases bu : b = u <;> by_cases zu : z = u <;> simp [K,au,bu,zu] at eb ez ⊢
    · exact (avoid a z i zu eb ez).elim
    · exact (avoid a b i bu ez eb).elim
    · exact h.inj _ _ _ _ eb ez
  · have rowcov (a) : row a ≠ none ↔ G.Adj u a := by
      unfold row
      split <;> simp_all
    intro a b
    by_cases au : a = u
    · simp [K,au,rowcov]
    by_cases bu : b = u
    · simpa [K,au,bu,rowcov] using (G.adj_comm u a)
    simpa [K,au,bu] using cover a b au bu

omit [DecidableEq V] [Fintype V] in
lemma exchange (h : Proper F) (c d : C) (W : Set V) (hu : u ∈ W)
    (closed : ∀ a ∈ W, ∀ b, link F c d a b → b ∈ W) :
    ∃ K : V → V → Option C, Proper K ∧ (∀ a b, K a b ≠ none ↔ F a b ≠ none) ∧
      (fun x : Spoke G u => K u x) = changed c d (fun x => F u x.val) ∧
      (fun (x : Spoke G u) i => other K u x i) =
        blocked (fun x => other F u x.val) {x | x.val ∈ W} c d := by
  let σ := Equiv.swap c d
  let K := fun a b => if a ∈ W then (F a b).map σ else F a b
  have fixed (a b) (ha : a ∈ W) (hb : b ∉ W) : (F a b).map σ = F a b := by
    cases e : F a b with
    | none => rfl
    | some i =>
      have ac : i ≠ c := fun eq => hb (closed a ha b (.inl (eq ▸ e)))
      have ad : i ≠ d := fun eq => hb (closed a ha b (.inr (eq ▸ e)))
      simp [σ,Equiv.swap_apply_of_ne_of_ne ac ad]
  have read (a b i) (ha : a ∈ W) : K a b = some i ↔ F a b = some (σ i) := by
    simp only [K,ha,ite_true]
    cases F a b with
    | none => simp
    | some j =>
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun e => by rw [← e]; simp [σ], fun e => by rw [e]; simp [σ]⟩
  refine ⟨K,⟨?_,fun a => by simp [K,h.loop],?_⟩,?_,?_,?_⟩
  · intro a b
    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
    · simp [K,ha,hb,h.sym a b]
    · simp [K,ha,hb,fixed a b ha hb,h.sym b a]
    · simp [K,ha,hb,fixed b a hb ha,h.sym a b]
    · simp [K,ha,hb,h.sym a b]
  · intro a b z i e f'
    by_cases ha : a ∈ W
    · exact h.inj _ _ _ _ ((read _ _ _ ha).mp e) ((read _ _ _ ha).mp f')
    simp [K,ha] at e f'
    exact h.inj _ _ _ _ e f'
  · intro a b
    unfold K
    split <;> simp
  · funext x
    simp [K,hu,changed,σ]
  · funext x i
    by_cases hx : x.val ∈ W
    · simp [other,blocked,hx,read _ _ _ hx,σ]
    · simp [other,blocked,hx,K]

variable {D : ℕ}

omit [DecidableEq V] in
lemma absent [DecidableRel G.Adj] {A : V → V → Option (Fin (D+1))}
    (bound : ∀ a, G.degree a ≤ D) (sub : ∀ a b, A a b ≠ none → G.Adj a b) (a : V) :
    ∃ c, missing (A a) c := by
  let p := fun b => (A a b).getD 0
  obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((G.neighborFinset a).image p).card < (univ : Finset (Fin (D+1))).card from
      card_image_le.trans_lt (by simpa using Nat.lt_succ_of_le (bound a)))
  refine ⟨c,fun b e => out (mem_image.mpr ⟨b,by simpa using sub a b (by simp [e]),?_⟩)⟩
  · simp [p,e]

/-- comb.chromatic.vizing.proof. Induct on the edge set, build a maximal
fan, exchange along the alternating path if necessary and fill the hole. -/
theorem vizing (G : SimpleGraph V) [DecidableRel G.Adj] (bound : ∀ a, G.degree a ≤ D) :
    ∃ F : V → V → Option (Fin (D+1)), Proper F ∧ Covers G F := by
  suffices go : ∀ H : SimpleGraph V, H ≤ G →
      ∃ F : V → V → Option (Fin (D+1)), Proper F ∧ Covers H F from go G le_rfl
  intro H
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    intro le
    by_cases nonempty : ∃ u v, H.Adj u v
    case neg =>
      push Not at nonempty
      exact ⟨fun _ _ => none,⟨by simp,by simp,by simp⟩,by simp [Covers,nonempty]⟩
    obtain ⟨u,v,uv⟩ := nonempty
    let L := H.deleteEdges {s(u,v)}
    have lt : L < H := by
      refine lt_of_le_not_ge (fun _ _ e => (deleteEdges_adj.mp e).1) (fun ge => ?_)
      exact (deleteEdges_adj.mp (ge uv)).2 (by simp)
    obtain ⟨A,h,cov⟩ := ih L lt (lt.le.trans le)
    have sub (a b) (e : A a b ≠ none) : H.Adj a b := lt.le ((cov a b).mp e)
    have off (a b) (au : a ≠ u) (bu : b ≠ u) : A a b ≠ none ↔ H.Adj a b := by
      rw [cov]
      simp [L,deleteEdges_adj,au,bu]
    let f := fun x : Spoke H u => A u x
    let B := fun x : Spoke H u => other A u x.val
    have hole (x : Spoke H u) : f x = none ↔ x.val = v := by
      change A u x = none ↔ _
      rw [← not_ne_iff, cov]
      simp [L,deleteEdges_adj,x.property,uv.ne]
    have unique (a b) (ea : f a = none) (eb : f b = none) : a = b :=
      Subtype.ext (((hole a).mp ea).trans ((hole b).mp eb).symm)
    have ok : legal B f := prepare (G := H) h
    obtain ⟨s,x,p,maximal⟩ := longest ⟨v,uv⟩ ((hole _).mpr rfl) B
    have free := absent bound (A := A) (fun a b e => le (sub a b e))
    obtain ⟨c,hc⟩ := free u
    obtain ⟨d,hd⟩ := free x.val
    have tip : ¬ B x d := by rintro ⟨y,_,e⟩; exact hd y e
    by_cases easy : missing f d
    · obtain ⟨g,hg,holes⟩ := fill ok p d easy tip
      apply install h off g hg
      intro y e
      obtain ⟨ey,out⟩ := holes y e
      apply out
      clear maximal hd tip holes out
      induction p with
      | start a ea => simp [unique y a ey ea]
      | next _ _ _ _ ih => exact mem_insert_of_mem ih
    unfold missing at easy
    push Not at easy
    obtain ⟨y,ey⟩ := easy
    have repeatEdge := maximal y d ey tip
    obtain ⟨W,hu,closed,endpoint⟩ := path h u c d hc ⟨y.val,ey⟩
    obtain ⟨K,hK,same,row,rest⟩ := exchange (G := H) h c d W hu closed
    have valid := prepare (G := H) (u := u) hK
    unfold ready at valid
    rw [row,rest] at valid
    have miss (a : Spoke H u) (no : f a ≠ some d) (nb : ¬ B a d) : missing (A a) d := by
      intro b e
      by_cases bu : b = u
      · subst b
        exact no ((h.sym _ _).trans e)
      exact nb ⟨b,bu,e⟩
    obtain ⟨g,hg,all⟩ := afterExchange ok p c d (fun a => hc a.val) tip
      (fun e => hd u ((h.sym _ _).trans e)) ⟨y,repeatEdge,ey⟩ unique {a | a.val ∈ W}
      (fun a ha b hb na nb ba bb => Subtype.ext
        (endpoint _ ha _ hb (miss a na ba) (miss b nb bb))) valid
    apply install hK (fun a b au bu => (same a b).trans (off a b au bu)) g _ all
    rw [rest]
    exact hg

end Arche.Lessons.Colourings.Vizing
