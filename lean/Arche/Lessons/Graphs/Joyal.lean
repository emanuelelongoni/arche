import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.Graphs.Pitman
open SimpleGraph Function Finset
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.Joyal
open Arche.Lessons.Graphs.Pitman

variable {V : Type} {g f : V → V} {a b : V} {l : List V}

inductive Chain (g : V → V) : V → V → List V → Prop
  | last (t) : g t = t → Chain g t t [t]
  | step {x y t s} : g x = y → x ≠ y → Chain g y t s → Chain g x t (x::s)

lemma endpoints (p : Chain g a b l) : a ∈ l ∧ b ∈ l ∧ g b = b := by
  induction p with
  | last t h => simp [h]
  | step _ _ _ ih => exact ⟨by simp,List.mem_cons_of_mem _ ih.2.1,ih.2.2⟩

lemma same (p : Chain g a b l) {s} (q : Chain g a b s) : l = s := by
  induction p generalizing s with
  | last t h => cases q <;> grind
  | step h ne _ ih =>
    cases q with
    | last => grind
    | step e _ q => rw [← h] at *; grind

lemma agreement (p : Chain g a b l) {c d} (q : Chain f c d l) :
    a = c ∧ b = d ∧ ∀ x ∈ l, g x = f x := by
  induction p generalizing c d with
  | last t h =>
    cases q with
    | last _ e => simp [h,e]
    | step _ _ z => have := (endpoints z).1; simp at this
  | step h ne z ih =>
    cases q with
    | last => have := (endpoints z).1; simp at this
    | step e _ q =>
      obtain ⟨u,v,w⟩ := ih q
      exact ⟨rfl,v,by intro x hx; rcases List.mem_cons.mp hx with rfl|b
                      · exact h.trans (u.trans e.symm)
                      · exact w _ b⟩

lemma build (f : V → V) (nd : l.Nodup) (ne : l ≠ []) :
    ∃ g a b, Chain g a b l ∧ (∀ x, x ∉ l → g x = f x) := by
  induction l with
  | nil => contradiction
  | cons x s ih =>
    by_cases h : s = []
    · subst s
      exact ⟨update f x x,x,x,.last _ (by simp),by simp; intros; simp_all⟩
    obtain ⟨g,y,t,p,off⟩ := ih nd.of_cons h
    have nx := (List.nodup_cons.mp nd).1
    have q : Chain (update g x y) y t s := by
      suffices ∀ {u v w}, Chain g u v w → x ∉ w → Chain (update g x y) u v w from this p nx
      intro u v w z
      induction z with
      | last v e =>
        intro h
        exact .last _ (by rw [update_of_ne (by grind),e])
      | step e b _ ih =>
        intro h
        exact .step (by rw [update_of_ne (by grind),e]) b (ih (by grind))
    exact ⟨update g x y,x,t,.step (by simp) (by rintro rfl; exact nx (endpoints p).1) q,
      fun v hv => by rw [update_of_ne (by grind),off _ (by grind)]⟩

lemma chainGood (p : Chain g a b l) (P : V → Prop) (base : P b)
    (step : ∀ x, g x ≠ x → P (g x) → P x) : ∀ x ∈ l, P x := by
  induction p with
  | last => simpa
  | step h d q ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact step _ (h ▸ d.symm) (by rw [h]; exact ih base _ (endpoints q).1)
    exact ih base x m

lemma eventual [Finite V] (f : V → V) (x : V) : ∃ i : ℕ, f^[i] x ∈ periodicPts f := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] x
  have aux (i j : ℕ) (lt : i < j) (eq : f^[i] x = f^[j] x) : f^[i] x ∈ periodicPts f := by
    refine ⟨j-i,by omega,?_⟩
    change f^[j-i] (f^[i] x) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
  rcases h.lt_or_gt with t|t
  · exact ⟨i,aux i j t e⟩
  exact ⟨j,aux j i t e.symm⟩

variable [LinearOrder V] [Fintype V]
def cycleList (f : V → V) := ((periodicPts f).toFinset.sort (· ≤ ·)).map f

lemma cycleMem (x : V) : x ∈ cycleList f ↔ x ∈ periodicPts f := by
  simp only [cycleList,List.mem_map,mem_sort,Set.mem_toFinset]
  exact ⟨by rintro ⟨u,h,rfl⟩; exact (bijOn_periodicPts f).mapsTo h,
    fun h => (bijOn_periodicPts f).surjOn h⟩

lemma forward (f : V → V) [Nonempty V] :
    ∃ g a b, Chain g a b (cycleList f) ∧ (∀ x, x ∉ periodicPts f → g x = f x) ∧
      Good g ∧ ∀ x, g x = x ↔ x = b := by
  have nd : (cycleList f).Nodup := by
    apply (List.nodup_map_iff_inj_on (sort_nodup _ _)).mpr
    simp only [mem_sort,Set.mem_toFinset]
    exact fun _ hx _ hy => (bijOn_periodicPts f).injOn hx hy
  obtain ⟨i,hi⟩ := eventual f (Classical.arbitrary V)
  obtain ⟨g,a,b,p,off⟩ := build f nd (by
    intro e; have := (cycleMem _).mpr hi; rw [e] at this; contradiction)
  simp_rw [cycleMem] at off
  have ind (P : V → Prop) (base : P b) (step : ∀ x, g x ≠ x → P (g x) → P x) (v) : P v := by
    obtain ⟨k,hk⟩ := eventual f v
    induction k generalizing v with
    | zero => exact chainGood p _ base step v ((cycleMem _).mpr hk)
    | succ k ih =>
      by_cases h : v ∈ periodicPts f
      · exact chainGood p _ base step v ((cycleMem _).mpr h)
      rw [iterate_succ_apply] at hk
      apply step
      · rw [off v h]; exact fun e => h ⟨1,by decide,e⟩
      rw [off v h]; exact ih _ hk
  exact ⟨g,a,b,p,off,fun P base => ind P (base b (endpoints p).2.2),
    fun x => ⟨ind (fun v => g v = v → v = b) (fun _ => rfl)
      (fun _ ne _ e => (ne e).elim) x,by rintro rfl; exact (endpoints p).2.2⟩⟩

omit [LinearOrder V] [Fintype V] in
lemma pathExists (h : Good g) (fix : ∀ x, g x = x ↔ x = b) (a : V) :
    ∃ l, Chain g a b l ∧ l.Nodup := by
  apply h (fun x => ∃ l, Chain g x b l ∧ l.Nodup) _ _ a
  · intro x hx
    rw [← (fix x).mp hx]
    exact ⟨_,.last _ hx,by simp⟩
  rintro x hx ⟨s,p,nd⟩
  have full : Chain g x b (x::s) := .step rfl hx.symm p
  refine ⟨_,full,List.nodup_cons.mpr ⟨?_,nd⟩⟩
  have aux {u v w} (q : Chain g u v w) (m : x ∈ w) :
      ∃ z, Chain g x v z ∧ z.length ≤ w.length := by
    induction q with
    | last t e =>
      simp at m
      subst x
      exact ⟨_,.last _ e,le_rfl⟩
    | step e d r ih =>
      rcases List.mem_cons.mp m with rfl|a
      · exact ⟨_,.step e d r,le_rfl⟩
      obtain ⟨z,hz,sz⟩ := ih a
      exact ⟨z,hz,by simp; omega⟩
  intro m
  obtain ⟨z,hz,sz⟩ := aux p m
  rw [same hz full,List.length_cons] at sz
  omega

omit [LinearOrder V] [Fintype V] in
lemma assign (s l : List V) (nd : s.Nodup) (len : s.length = l.length) (g : V → V) :
    ∃ f : V → V, s.map f = l ∧ ∀ x, x ∉ s → f x = g x := by
  induction s generalizing l with
  | nil => exact ⟨g,by cases l <;> simp_all,by simp⟩
  | cons x s ih =>
    cases l with
    | nil => simp at len
    | cons y l =>
      obtain ⟨f,e,off⟩ := ih l nd.of_cons (by simpa using len)
      have eq : s.map (update f x y) = s.map f := List.map_inj_left.mpr fun v hv =>
        update_of_ne (by rintro rfl; exact (List.nodup_cons.mp nd).1 hv) _ _
      exact ⟨update f x y,by simp [eq,e],fun v hv => by
        rw [update_of_ne (by grind),off _ (by grind)]⟩

lemma inverse (h : Good g) (fix : ∀ x, g x = x ↔ x = b) (a : V) :
    ∃ f, Chain g a b (cycleList f) ∧ ∀ x, x ∉ periodicPts f → g x = f x := by
  obtain ⟨l,p,nd⟩ := pathExists h fix a
  let s := l.toFinset.sort (· ≤ ·)
  have mem (x) : x ∈ s ↔ x ∈ l := by simp [s]
  obtain ⟨f,eq,off⟩ := assign s l (sort_nodup _ _) (by simp [s,List.toFinset_card_of_nodup nd]) g
  have into (x) (hx : x ∈ l) : f x ∈ l := by
    have := List.mem_map_of_mem (f := f) ((mem x).mpr hx)
    rwa [eq] at this
  let U := {x // x ∈ l}
  let F : U → U := fun x => ⟨f x.val,into _ x.property⟩
  have inj : Injective F := by
    have d : (s.map f).Nodup := eq.symm ▸ nd
    intro x y e
    exact Subtype.ext ((List.nodup_map_iff_inj_on (sort_nodup _ _)).mp d _
      ((mem _).mpr x.property) _ ((mem _).mpr y.property) (congrArg Subtype.val e))
  have per (x) : x ∈ periodicPts f ↔ x ∈ l := by
    constructor
    · apply h (fun v => v ∈ periodicPts f → v ∈ l) _ _ x
      · intro v hv _
        rw [(fix _).mp hv]; exact (endpoints p).2.1
      intro v _ ih hv
      by_contra ne
      have e : f v ∈ l := by rw [off v (mt (mem v).mp ne)]; exact ih (by
        rw [← off v (mt (mem v).mp ne)]; exact (bijOn_periodicPts f).mapsTo hv)
      obtain ⟨k,hk,hv⟩ := mem_periodicPts.mp hv
      cases k with
      | zero => omega
      | succ k =>
        have iter (n : ℕ) : f^[n] (f v) ∈ l := by
          induction n with
          | zero => exact e
          | succ n ih => rw [iterate_succ_apply']; exact into _ ih
        apply ne
        have endp : f^[k] (f v) = v := by rw [← iterate_succ_apply]; exact hv
        exact endp ▸ iter k
    · intro hx
      obtain ⟨n,hn,ht⟩ := inj.mem_periodicPts ⟨x,hx⟩
      exact ⟨n,hn,ht.map (show Semiconj (Subtype.val : U → V) F f from fun _ => rfl)⟩
  have set : (periodicPts f).toFinset = l.toFinset := by ext; simp [per]
  refine ⟨f,by rw [cycleList,set]; exact eq.symm ▸ p,fun v hv => ?_⟩
  exact (off v (fun e => hv ((per v).mpr ((mem v).mp e)))).symm

/-- comb.graphs.cayley.proof-by-functions. Permute the sorted periodic vertices into
the head-to-tail chain. The inverse reads that chain and follows parents off it. -/
theorem joyal [Nonempty V] : Nonempty ((V → V) ≃ (Trees V × V × V)) := by
  choose g a b p off good fix using forward (V := V)
  let E (f : V → V) : Trees V × V × V :=
    (⟨underlying (g f),rooted (good f) (b f) (fix f)⟩,a f,b f)
  have inj : Injective E := by
    intro f k e
    have trees : underlying (g f) = underlying (g k) := congrArg (fun z => z.1.val) e
    have ha : a f = a k := congrArg (fun z => z.2.1) e
    have hb : b f = b k := congrArg (fun z => z.2.2) e
    have eq := uniqueParent (good f) (fun x hx => (fix k x).mpr
      (((fix f x).mp hx).trans hb)) trees.le
    have pf := p f
    rw [eq,ha,hb] at pf
    have lists := same pf (p k)
    have sets : periodicPts f = periodicPts k := by
      ext x
      rw [← cycleMem,lists,cycleMem]
    funext x
    by_cases h : x ∈ periodicPts f
    · unfold cycleList at lists
      rw [← sets] at lists
      exact List.map_inj_left.mp lists x (by simpa)
    rw [← off f x h,← off k x (by rwa [← sets]),eq]
  have surj : Surjective E := by
    rintro ⟨T,u,v⟩
    obtain ⟨q,hq,fx,qt⟩ := orient T.val T.property v
    obtain ⟨f,path,other⟩ := inverse hq fx u
    obtain ⟨ha,hb,agree⟩ := agreement (p f) path
    have eq : g f = q := by
      funext x
      by_cases h : x ∈ periodicPts f
      · exact agree x ((cycleMem _).mpr h)
      exact (off f x h).trans (other x h).symm
    exact ⟨f,Prod.ext (Subtype.ext (show underlying (g f) = T.val by rw [eq,qt]))
      (Prod.ext ha hb)⟩
  exact ⟨Equiv.ofBijective E ⟨inj,surj⟩⟩

/-- comb.graphs.cayley.proof-by-functions. Cancel the two independent marks. -/
theorem cayley {n : ℕ} (hc : Fintype.card V = n+2) :
    Nat.card (Trees V) = (n+2)^n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := joyal (V := V)
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun, Nat.card_eq_fintype_card (α := V),hc,
    pow_add, sq] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h.symm

end Arche.Lessons.Graphs.Joyal
