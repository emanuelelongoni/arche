import Mathlib

namespace Arche.Lessons.Matchings.Flow
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def net (f : V → V → R) (x : V) := ∑ y, (f x y - f y x)
def cap (c : V → V → R) (S : Finset V) := ∑ x ∈ S, ∑ y ∈ Sᶜ, c x y
def Cut (s t : V) (S : Finset V) := s ∈ S ∧ t ∉ S
def Bounds (c f : V → V → R) := ∀ i j, 0 ≤ f i j ∧ f i j ≤ c i j
def Feasible (s t : V) (c f : V → V → R) :=
  Bounds c f ∧ ∀ x, x ≠ s → x ≠ t → net f x = 0

variable {s t : V} {c f : V → V → R} {S : Finset V}

omit [IsStrictOrderedRing R] in
lemma balance (hf : Feasible s t c f) (hs : Cut s t S) :
    net f s = cap (fun x y => f x y - f y x) S := by
  have eq : ∑ x ∈ S, net f x = net f s :=
    sum_eq_single_of_mem s hs.1 fun x hx ne => hf.2 x ne (by rintro rfl; exact hs.2 hx)
  rw [← eq]
  unfold net cap
  have splitRow (x : V) := sum_add_sum_compl S (fun y => f x y - f y x)
  simp_rw [← splitRow]
  rw [sum_add_distrib]
  suffices (∑ x ∈ S, ∑ y ∈ S, (f x y - f y x)) = 0 by rw [this,zero_add]
  simp_rw [sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

lemma weak (hf : Feasible s t c f) (hs : Cut s t S) : net f s ≤ cap c S := by
  rw [balance hf hs]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    (sub_le_self _ (hf.1 y x).1).trans (hf.1 x y).2

-- Search by extending simple paths only to a fresh point. P records their effect.
lemma explore (s : V) (E : V → V → Prop) (P : Finset V → V → Prop)
    (start : P {s} s) (mono : ∀ S T, S ⊆ T → ∀ x, P S x → P T x)
    (step : ∀ S x y, x ∈ S → y ∉ S → E x y → P S x → P (insert y S) y) :
    ∃ S : Finset V, s ∈ S ∧ (∀ x ∈ S, P S x) ∧ ∀ x ∈ S, ∀ y, E x y → y ∈ S := by
  classical
  let good := univ.filter (fun S : Finset V => s ∈ S ∧ ∀ x ∈ S, P S x)
  have init : ({s} : Finset V) ∈ good := by simp [good,start]
  obtain ⟨S,hS,hmax⟩ := exists_max_image good card ⟨_,init⟩
  obtain ⟨hs,hp⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hp,?_⟩
  intro x hx y h
  by_contra hy
  have bigger : insert y S ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem hs,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact step S x z hx hy h (hp x hx)
    exact mono S _ (subset_insert ..) z (hp z hz)
  have := hmax _ bigger
  rw [card_insert_of_notMem hy] at this
  omega

def bump (g : V → V → ℤ) (x y : V) (d : ℤ) (i j : V) :=
  g i j + if i = x ∧ j = y then d else 0

lemma shift (g : V → V → ℤ) (x y : V) (d : ℤ) (i : V) :
    net (bump g x y d) i = net g i + (if i = x then d else 0) - (if i = y then d else 0) := by
  simp only [net,bump,sum_sub_distrib,sum_add_distrib,ite_and]
  simp [sum_ite_irrel]
  ring

variable {C F : V → V → ℤ}

def OpenStep (C F : V → V → ℤ) (x y : V) := F x y < C x y ∨ 0 < F y x

def PathEffect (s : V) (C F : V → V → ℤ) (S : Finset V) (x : V) :=
  ∃ g, Bounds C g ∧ (∀ i j, i ∉ S ∨ j ∉ S → g i j = F i j) ∧
    ∀ i, net g i = net F i + (if i = s then 1 else 0) - (if i = x then 1 else 0)

lemma extendPath (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∉ S)
    (e : OpenStep C F x y) (p : PathEffect s C F S x) : PathEffect s C F (insert y S) y := by
  obtain ⟨g,b,h,n⟩ := p
  have out : ∀ i j, i ∉ insert y S ∨ j ∉ insert y S → g i j = F i j := by
    intro i j m
    apply h
    grind
  by_cases a : F x y < C x y
  · refine ⟨bump g x y 1,?_,?_,?_⟩
    · intro i j
      unfold bump
      split
      · next eq =>
          obtain ⟨rfl,rfl⟩ := eq
          have := b i j
          have := h i j (.inr hy)
          omega
      simpa using b i j
    · intro i j m
      rw [bump,out i j m]
      grind
    · intro i
      rw [shift,n]
      ring
  · have l := Or.resolve_left e a
    refine ⟨bump g y x (-1),?_,?_,?_⟩
    · intro i j
      unfold bump
      split
      · next eq =>
          obtain ⟨rfl,rfl⟩ := eq
          have := b i j
          have := h i j (.inl hy)
          omega
      simpa using b i j
    · intro i j m
      rw [bump,out i j m]
      grind
    · intro i
      rw [shift,n]
      split_ifs <;> omega

lemma improve (ne : s ≠ t) (hf : Feasible s t C F) :
    (∃ g, Feasible s t C g ∧ net g s = net F s + 1) ∨
    ∃ S, Cut s t S ∧ net F s = cap C S := by
  have start : PathEffect s C F {s} s :=
    ⟨F,hf.1,fun _ _ _ => rfl,fun _ => by simp⟩
  have mono : ∀ S T : Finset V, S ⊆ T → ∀ x, PathEffect s C F S x → PathEffect s C F T x := by
    rintro S T h x ⟨g,b,u,n⟩
    exact ⟨g,b,fun i j m => u i j (m.imp (mt (@h i)) (mt (@h j))),n⟩
  obtain ⟨S,hs,hp,closed⟩ := explore s (OpenStep C F) _ start mono extendPath
  by_cases ht : t ∈ S
  · obtain ⟨g,b,_,n⟩ := hp t ht
    exact .inl ⟨g,⟨b,fun i a d => by simp [n,hf.2 i a d,a,d]⟩,by simp [n,ne]⟩
  right
  refine ⟨S,⟨hs,ht⟩,?_⟩
  rw [balance hf (show Cut s t S from ⟨hs,ht⟩)]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have h : ¬ OpenStep C F x y := mt (closed x hx y) (mem_compl.mp hy)
  change F x y - F y x = C x y
  unfold OpenStep at h
  have := hf.1 x y
  have := hf.1 y x
  omega

lemma terminate (ne : s ≠ t) (hf : Feasible s t C F) (m : ℕ)
    (bound : cap C {s} - net F s ≤ m) :
    ∃ g S, Feasible s t C g ∧ Cut s t S ∧ net g s = cap C S := by
  induction m generalizing F with
  | zero =>
    rcases improve ne hf with ⟨g,hg,e⟩ | ⟨S,hS,e⟩
    · have := weak hg (show Cut s t {s} from by simp [Cut,ne.symm])
      omega
    · exact ⟨F,S,hf,hS,e⟩
  | succ m ih =>
    rcases improve ne hf with ⟨g,hg,e⟩ | ⟨S,hS,e⟩
    · exact ih hg (by omega)
    · exact ⟨F,S,hf,hS,e⟩

def real (F : V → V → ℤ) := fun i j => (F i j : ℝ)

omit [DecidableEq V] in
lemma castNet (F : V → V → ℤ) (i : V) : net (real F) i = ((net F i : ℤ) : ℝ) := by
  simp [net,real]

/-- comb.order.max-flow.proof. An integral optimizer against all real flows and all cuts. -/
theorem maxFlow (ne : s ≠ t) (hc : ∀ i j, 0 ≤ C i j) :
    ∃ F S, Feasible s t C F ∧ Cut s t S ∧ net F s = cap C S ∧
      Feasible s t (real C) (real F) ∧
      (∀ g, Feasible s t (real C) g → net g s ≤ ((net F s : ℤ) : ℝ)) ∧
      ∀ T, Cut s t T → cap C S ≤ cap C T := by
  have zero : Feasible s t C 0 := ⟨fun i j => ⟨le_rfl,hc i j⟩,by simp [net]⟩
  obtain ⟨F,S,hf,hs,e⟩ := terminate ne zero (cap C {s} - net (0 : V → V → ℤ) s).toNat (by omega)
  refine ⟨F,S,hf,hs,e,⟨?_,?_⟩,?_,?_⟩
  · intro i j
    unfold real
    exact_mod_cast hf.1 i j
  · intro x a b
    rw [castNet,hf.2 x a b,Int.cast_zero]
  · intro g hg
    rw [e]
    simpa [cap,real] using weak hg hs
  · intro T ht
    rw [← e]
    exact weak hf ht

end Arche.Lessons.Matchings.Flow
