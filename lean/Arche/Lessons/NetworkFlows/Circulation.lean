import Arche.Lessons.NetworkFlows.MaxFlow

/-!
# Circulations with lower bounds (comb.flows.circulation.proof)

The new network has the points `V ⊕ Bool`: the new source is `inr true`, the new sink `inr false`.
Its construction works over every ordered ring, and is used for the reals and for the integers.
-/

namespace Arche.Lessons.NetworkFlows.Circulation
open Finset
open Arche.Lessons.Matchings.Flow (net cap Cut Bounds Feasible real castNet)
open Arche.Lessons.NetworkFlows.Network (Capacity)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A circulation for the lower bounds `l` and the upper bounds `c`. -/
def Circ (l c f : V → V → R) := (∀ x y, l x y ≤ f x y ∧ f x y ≤ c x y) ∧ ∀ x, net f x = 0

/-- The sum of all `f x y` with `x ∈ S` and `y ∈ T`. -/
def between (f : V → V → R) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, f x y

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Adding the balances of the points of `S`. -/
lemma sum_net (f : V → V → R) (S : Finset V) :
    ∑ x ∈ S, net f x = between f S Sᶜ - between f Sᶜ S := by
  have h : ∀ x, net f x = (∑ y ∈ S, f x y - ∑ y ∈ S, f y x)
      + (∑ y ∈ Sᶜ, f x y - ∑ y ∈ Sᶜ, f y x) := by
    intro x
    rw [net, ← sum_add_sum_compl S]
    simp only [sum_sub_distrib]
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    show ∑ x ∈ S, ∑ y ∈ S, f x y = ∑ x ∈ S, ∑ y ∈ S, f y x from sum_comm,
    show ∑ x ∈ S, ∑ y ∈ Sᶜ, f y x = between f Sᶜ S from sum_comm]
  simp [between]

/-- Step 1. The condition is necessary. -/
lemma necessary {l c f : V → V → R} (h : Circ l c f) (S : Finset V) :
    between l Sᶜ S ≤ between c S Sᶜ := by
  have e := sum_net f S
  rw [sum_eq_zero fun x _ => h.2 x] at e
  calc between l Sᶜ S ≤ between f Sᶜ S := sum_le_sum fun x _ => sum_le_sum fun y _ => (h.1 x y).1
    _ = between f S Sᶜ := (sub_eq_zero.mp e.symm).symm
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => (h.1 x y).2

/-- What must be added to the balance of `l` at `x`. -/
def need (l : V → V → R) (x : V) := -net l x

/-- The capacities of the new network. -/
def newCap (l c : V → V → R) : V ⊕ Bool → V ⊕ Bool → R
  | .inr true, .inl x => max (need l x) 0
  | .inl x, .inr false => max (-need l x) 0
  | .inl x, .inl y => if x = y then 0 else c x y - l x y
  | _, _ => 0

/-- The value that is wanted. -/
def B (l : V → V → R) := ∑ x, max (need l x) 0

omit [DecidableEq V] [IsStrictOrderedRing R] [LinearOrder R] in
lemma sum_need (l : V → V → R) : ∑ x, need l x = 0 := by
  classical
  have := sum_net l univ
  simp [between] at this
  simp [need, this]

omit [DecidableEq V] in
lemma parts (b : R) : max b 0 - max (-b) 0 = b := by
  rcases le_total b 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

omit [DecidableEq V] in
lemma B_eq (l : V → V → R) : ∑ x, max (-need l x) 0 = B l := by
  have h : ∑ x, (max (need l x) 0 - max (-need l x) 0) = 0 := by
    simp_rw [parts]
    exact sum_need l
  rw [sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

lemma newCap_nonneg {l c : V → V → R} (h : ∀ x y, l x y ≤ c x y) (x y) : 0 ≤ newCap l c x y := by
  rcases x with x | (_ | _) <;> rcases y with y | (_ | _) <;> simp only [newCap] <;>
    first
      | exact le_rfl
      | exact le_max_right _ _
      | (split_ifs
         · exact le_rfl
         · exact sub_nonneg.mpr (h x y))

/-- The circulation that belongs to a flow in the new network. -/
def back (l : V → V → R) (g : V ⊕ Bool → V ⊕ Bool → R) (x y : V) :=
  if x = y then l x y else l x y + g (.inl x) (.inl y)

/-- The flow in the new network that belongs to a circulation. -/
def forth (l f : V → V → R) : V ⊕ Bool → V ⊕ Bool → R
  | .inr true, .inl x => max (need l x) 0
  | .inl x, .inr false => max (-need l x) 0
  | .inl x, .inl y => if x = y then 0 else f x y - l x y
  | _, _ => 0

/-- Step 2, from flows to circulations. A flow with the value `B` uses all steps from the source and
all steps to the sink completely, so its part on `V` has the balances that are needed. -/
lemma back_circ {l c : V → V → R} (h : ∀ x y, l x y ≤ c x y) {g : V ⊕ Bool → V ⊕ Bool → R}
    (hg : Feasible (.inr true) (.inr false) (newCap l c) g)
    (val : net g (.inr true) = B l) : Circ l c (back l g) := by
  have z : ∀ x y, newCap l c x y = 0 → g x y = 0 := fun x y e =>
    le_antisymm (e ▸ (hg.1 x y).2) (hg.1 x y).1
  have fromSource : ∀ x, g (.inr true) (.inl x) = max (need l x) 0 := by
    have e : ∑ x, g (.inr true) (.inl x) = ∑ x, max (need l x) 0 := by
      rw [← B, ← val, net]
      simp [z (.inl _) (.inr true) rfl, z (.inr true) (.inr false) rfl,
        z (.inr false) (.inr true) rfl]
    intro x
    exact (sum_eq_sum_iff_of_le fun x _ => (hg.1 (.inr true) (.inl x)).2).mp e x (mem_univ x)
  have valSink : net g (.inr false) = -B l := by
    have e := sum_net g univ
    simp only [between, compl_univ, sum_empty, sum_const_zero, sub_zero] at e
    rw [Fintype.sum_sum_type, Fintype.sum_bool, val,
      sum_eq_zero fun x _ => hg.2 (.inl x) (by simp) (by simp)] at e
    linarith
  have toSink : ∀ x, g (.inl x) (.inr false) = max (-need l x) 0 := by
    have e : ∑ x, g (.inl x) (.inr false) = ∑ x, max (-need l x) 0 := by
      rw [B_eq, ← neg_neg (B l), ← valSink, net]
      simp [z (.inr false) (.inl _) rfl, z (.inr true) (.inr false) rfl,
        z (.inr false) (.inr true) rfl]
    intro x
    exact (sum_eq_sum_iff_of_le fun x _ => (hg.1 (.inl x) (.inr false)).2).mp e x (mem_univ x)
  have inner : ∀ x, ∑ y, (g (.inl x) (.inl y) - g (.inl y) (.inl x)) = need l x := by
    intro x
    have e := hg.2 (.inl x) (by simp) (by simp)
    rw [net, Fintype.sum_sum_type, Fintype.sum_bool, fromSource, toSink,
      z (.inl x) (.inr true) rfl, z (.inr false) (.inl x) rfl] at e
    have := parts (need l x)
    linarith
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold back
    split_ifs with e
    · exact ⟨le_rfl, h x y⟩
    · have b := hg.1 (.inl x) (.inl y)
      simp only [newCap, e, ite_false] at b
      constructor <;> linarith
  · have e : net (back l g) x = net l x + ∑ y, (g (.inl x) (.inl y) - g (.inl y) (.inl x)) := by
      rw [net, net, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold back
      by_cases e : x = y
      · subst e
        simp
      · simp only [e, Ne.symm e, ite_false]
        ring
    rw [e, inner, need]
    ring

/-- Step 2, from circulations to flows: the difference to `l`, with full use of the new steps. -/
lemma forth_flow {l c f : V → V → R} (h : Circ l c f) :
    Feasible (.inr true) (.inr false) (newCap l c) (forth l f) ∧
      net (forth l f) (.inr true) = B l ∧ back l (forth l f) = fun x y => if x = y then l x y
        else f x y := by
  refine ⟨⟨fun x y => ?_, ?_⟩, ?_, ?_⟩
  · rcases x with x | (_ | _) <;> rcases y with y | (_ | _) <;> simp only [newCap, forth] <;>
      first
        | exact ⟨le_rfl, le_rfl⟩
        | exact ⟨le_max_right _ _, le_rfl⟩
        | (split_ifs
           · exact ⟨le_rfl, le_rfl⟩
           · have := h.1 x y
             constructor <;> linarith)
  · rintro (x | (_ | _)) a b
    · rw [net, Fintype.sum_sum_type, Fintype.sum_bool]
      have e : ∑ y, (forth l f (.inl x) (.inl y) - forth l f (.inl y) (.inl x))
          = net f x - net l x := by
        rw [net, net, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases e : x = y
        · subst e
          simp
        · simp only [forth, e, Ne.symm e, ite_false]
          ring
      rw [e, h.2 x]
      have := parts (need l x)
      simp only [forth]
      unfold need at *
      linarith
    · exact absurd rfl b
    · exact absurd rfl a
  · simp [net, forth, B]
  · funext x y
    unfold back forth
    split_ifs <;> simp

/-- The cut of the new network that consists of `S` and the source. -/
def withSource (S : Finset V) : Finset (V ⊕ Bool) := S.map .inl ∪ {.inr true}

/-- Step 3. The capacity of the cut that belongs to `S`. -/
lemma cap_new (l c : V → V → R) (S : Finset V) :
    cap (newCap l c) (withSource S) = B l + between c S Sᶜ - between l Sᶜ S := by
  have ind : cap (newCap l c) (withSource S) = ∑ x, ∑ y,
      if x ∈ withSource S ∧ y ∉ withSource S then newCap l c x y else 0 := by
    unfold cap
    rw [← sum_filter_add_sum_filter_not univ (· ∈ withSource S)]
    rw [sum_eq_zero (s := univ.filter (· ∉ withSource S))]
    · rw [add_zero, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun x hx => ?_
      simp only [hx, true_and, ← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    · intro x hx
      simp [(mem_filter.mp hx).2]
  have inl : ∀ x : V, (.inl x : V ⊕ Bool) ∈ withSource S ↔ x ∈ S := by simp [withSource]
  have source : (.inr true : V ⊕ Bool) ∈ withSource S := by simp [withSource]
  have sink : (.inr false : V ⊕ Bool) ∉ withSource S := by simp [withSource]
  have raw : cap (newCap l c) (withSource S) = ∑ x ∈ Sᶜ, max (need l x) 0
      + ∑ x ∈ S, max (-need l x) 0 + (between c S Sᶜ - between l S Sᶜ) := by
    have mid : ∑ x ∈ S, ∑ y ∈ Sᶜ, newCap l c (.inl x) (.inl y)
        = between c S Sᶜ - between l S Sᶜ := by
      simp only [between, ← sum_sub_distrib]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have : x ≠ y := by rintro rfl; exact mem_compl.mp hy hx
      simp [newCap, this]
    rw [ind, ← mid]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, inl, source, sink]
    simp only [newCap, not_true, not_false_iff, and_true, true_and, and_false, false_and, ite_true,
      ite_false, sum_const_zero, add_zero, zero_add, sum_add_distrib]
    have a : ∑ x, (if x ∉ S then max (need l x) 0 else 0) = ∑ x ∈ Sᶜ, max (need l x) 0 := by
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    have b : ∑ x, (if x ∈ S then max (-need l x) 0 else 0) = ∑ x ∈ S, max (-need l x) 0 := by
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    have d : ∑ x, ∑ y, (if x ∈ S ∧ y ∉ S then (if x = y then 0 else c x y - l x y) else 0)
        = ∑ x ∈ S, ∑ y ∈ Sᶜ, (if x = y then 0 else c x y - l x y) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S),
        sum_eq_zero (s := univ.filter (· ∉ S)) (fun x hx => by simp [(mem_filter.mp hx).2]),
        add_zero, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun x hx => ?_
      simp only [hx, true_and, ← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [a, b, d]
    ring
  have split := sum_add_sum_compl S fun x => max (need l x) 0
  have pn : ∑ x ∈ S, max (need l x) 0 - ∑ x ∈ S, max (-need l x) 0 = ∑ x ∈ S, need l x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => parts _
  have bal : ∑ x ∈ S, need l x = between l Sᶜ S - between l S Sᶜ := by
    have := sum_net l S
    simp only [need, sum_neg_distrib, this]
    ring
  rw [raw]
  unfold B
  linarith

/-- Every cut of the new network has this form. -/
lemma cut_form {T : Finset (V ⊕ Bool)} (h : Cut (.inr true) (.inr false) T) :
    ∃ S : Finset V, T = withSource S := by
  refine ⟨univ.filter fun x => .inl x ∈ T, ?_⟩
  ext x
  rcases x with x | (_ | _) <;> simp [withSource, h.1, h.2]

/-- If the condition holds, every cut has at least the capacity `B`, and one has exactly this. -/
lemma smallest_cut {l c : V → V → R} (h : ∀ S, between l Sᶜ S ≤ between c S Sᶜ)
    {T : Finset (V ⊕ Bool)} (hT : Cut (.inr true) (.inr false) T)
    (min : ∀ T', Cut (.inr true) (.inr false) T' → cap (newCap l c) T ≤ cap (newCap l c) T') :
    cap (newCap l c) T = B l := by
  apply le_antisymm
  · have e := min (withSource ∅) (by simp [Cut, withSource])
    rw [cap_new] at e
    simpa [between] using e
  · obtain ⟨S, rfl⟩ := cut_form hT
    rw [cap_new]
    have := h S
    linarith

/-- Step 4 for real bounds. -/
lemma sufficient {l c : V → V → ℝ} (h : ∀ x y, l x y ≤ c x y)
    (cond : ∀ S, between l Sᶜ S ≤ between c S Sᶜ) : ∃ f, Circ l c f := by
  have hc : Capacity (newCap l c) := ⟨newCap_nonneg h, by rintro (x | (_ | _)) <;> simp [newCap]⟩
  obtain ⟨g, hg, -, T, hT, e, min⟩ :=
    MaxFlow.maximum (s := .inr true) (t := .inr false) (by simp) hc
  exact ⟨_, back_circ h hg (e ▸ smallest_cut cond hT min)⟩

/-- Step 4 for integer bounds, with the flow with integer values of comb.order.max-flow. -/
lemma sufficient_int {l c : V → V → ℤ} (h : ∀ x y, l x y ≤ c x y)
    (cond : ∀ S, between l Sᶜ S ≤ between c S Sᶜ) : ∃ f, Circ l c f := by
  obtain ⟨g, T, hg, hT, e, -, -, min⟩ := Arche.Lessons.Matchings.Flow.maxFlow
    (s := .inr true) (t := .inr false) (by simp) (newCap_nonneg h)
  exact ⟨_, back_circ h hg (e ▸ smallest_cut cond hT min)⟩

/-- comb.flows.circulation.proof (a). -/
theorem hoffman {l c : V → V → ℝ} (h : ∀ x y, l x y ≤ c x y) :
    (∃ f, Circ l c f) ↔ ∀ S, between l Sᶜ S ≤ between c S Sᶜ :=
  ⟨fun ⟨_, hf⟩ => necessary hf, sufficient h⟩

/-- comb.flows.circulation.proof (b). -/
theorem integral {l c : V → V → ℤ} (h : ∃ f, Circ (real l) (real c) f) :
    ∃ f : V → V → ℤ, Circ (real l) (real c) (real f) := by
  obtain ⟨f, hf⟩ := h
  have hlc : ∀ x y, l x y ≤ c x y := fun x y => by
    have := (hf.1 x y).1.trans (hf.1 x y).2
    unfold real at this
    exact_mod_cast this
  obtain ⟨g, hg⟩ := sufficient_int hlc fun S => by
    have := necessary hf S
    unfold between real at *
    exact_mod_cast this
  refine ⟨g, fun x y => ?_, fun x => ?_⟩
  · have := hg.1 x y
    unfold real
    exact_mod_cast this
  · rw [castNet, hg.2 x, Int.cast_zero]

/-- comb.flows.circulation.proof. Both parts together. -/
theorem certificate {l c : V → V → ℝ} (h : ∀ x y, l x y ≤ c x y) :
    ((∃ f, Circ l c f) ↔ ∀ S, between l Sᶜ S ≤ between c S Sᶜ) ∧
    ((∃ f, Circ l c f) → (∀ x y, ∃ m n : ℤ, l x y = m ∧ c x y = n) →
      ∃ f, Circ l c f ∧ ∀ x y, ∃ n : ℤ, f x y = n) := by
  refine ⟨hoffman h, fun hf int => ?_⟩
  choose m n hm hn using int
  obtain rfl : l = real m := by funext x y; exact hm x y
  obtain rfl : c = real n := by funext x y; exact hn x y
  obtain ⟨f, hf⟩ := integral hf
  exact ⟨_, hf, fun x y => ⟨f x y, rfl⟩⟩

end Arche.Lessons.NetworkFlows.Circulation
