import Arche.Lessons.Knots.Diagram

/-! Knot diagrams in the plane (`top.knots.diagram`) as a closed curve through its crossings, with the
regions of the plane, and the height of `top.knots.alexander.proof`, step 3. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.KnotPlane
open Arche.Lessons.Knots Diagram

variable {V : Type}

/-- The curve passes twice through each crossing `v`, above as `(v, true)` and below as `(v, false)`. A piece
of the curve between two passages is named by the passage where it starts, and `next` gives the passage where
it ends. A side of a piece is its right side (`false`) or its left side (`true`). Around a crossing four
corners join sides. At a positive crossing the lower strand goes from the right of the upper one to its left,
at a negative crossing (`sign v = false`) from the left to the right. -/
inductive Corner (next : Equiv.Perm (V × Bool)) (sign : V → Bool) :
    (V × Bool) × Bool → (V × Bool) × Bool → Prop
  | ne (v : V) (h : sign v = true) : Corner next sign ((v, true), false) (next.symm (v, false), false)
  | nw (v : V) (h : sign v = true) : Corner next sign ((v, true), true) ((v, false), false)
  | sw (v : V) (h : sign v = true) : Corner next sign (next.symm (v, true), true) ((v, false), true)
  | se (v : V) (h : sign v = true) : Corner next sign (next.symm (v, true), false) (next.symm (v, false), true)
  | ne' (v : V) (h : sign v = false) : Corner next sign ((v, true), false) ((v, false), true)
  | nw' (v : V) (h : sign v = false) : Corner next sign ((v, true), true) (next.symm (v, false), true)
  | sw' (v : V) (h : sign v = false) : Corner next sign (next.symm (v, true), true) (next.symm (v, false), false)
  | se' (v : V) (h : sign v = false) : Corner next sign (next.symm (v, true), false) ((v, false), false)

/-- The regions: sides of pieces, joined at the corners. -/
abbrev Region (next : Equiv.Perm (V × Bool)) (sign : V → Bool) := Quot (Corner next sign)

/-- An oriented knot diagram with the crossings `V`, at least one: a single closed curve whose number of
regions is that of a plane figure with `|V|` crossings and `2|V|` pieces, by Euler's formula. -/
structure KnotDiagram (V : Type) [Fintype V] where
  next : Equiv.Perm (V × Bool)
  sign : V → Bool
  single : ∀ p q, ∃ n : ℕ, (next ^ n) p = q
  planar : Nat.card (Region next sign) = Fintype.card V + 2

namespace KnotDiagram
variable [Fintype V] (K : KnotDiagram V)

include K in
lemma nonempty : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : IsEmpty (Region K.next K.sign) := ⟨fun r => by
    induction r using Quot.ind with | _ a => exact h.elim a.1.1⟩
  have := K.planar
  simp at this

/-- A property of pieces that `next` keeps holds for all or for none. -/
lemma along {S : V × Bool → Prop} (h : ∀ p, S p ↔ S (K.next p)) (p q : V × Bool) : S p ↔ S q := by
  obtain ⟨n, rfl⟩ := K.single p q
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← h]; exact ih

def side (p : V × Bool) (l : Bool) : Region K.next K.sign := Quot.mk _ (p, l)

/-- The four corners in one statement. -/
lemma corners (v : V) (h : K.sign v = true) :
    K.side (v, true) false = K.side (K.next.symm (v, false)) false ∧
    K.side (v, true) true = K.side (v, false) false ∧
    K.side (K.next.symm (v, true)) true = K.side (v, false) true ∧
    K.side (K.next.symm (v, true)) false = K.side (K.next.symm (v, false)) true :=
  ⟨Quot.sound (.ne v h), Quot.sound (.nw v h), Quot.sound (.sw v h), Quot.sound (.se v h)⟩

lemma corners' (v : V) (h : K.sign v = false) :
    K.side (v, true) false = K.side (v, false) true ∧
    K.side (v, true) true = K.side (K.next.symm (v, false)) true ∧
    K.side (K.next.symm (v, true)) true = K.side (K.next.symm (v, false)) false ∧
    K.side (K.next.symm (v, true)) false = K.side (v, false) false :=
  ⟨Quot.sound (.ne' v h), Quot.sound (.nw' v h), Quot.sound (.sw' v h), Quot.sound (.se' v h)⟩

/-- All regions are connected by crossing pieces of the curve. -/
lemma connected {S : Region K.next K.sign → Prop} (h : ∀ p, S (K.side p false) ↔ S (K.side p true))
    (r r' : Region K.next K.sign) : S r ↔ S r' := by
  have step : ∀ p, S (K.side (K.next.symm p) true) ↔ S (K.side p true) := by
    rintro ⟨v, b⟩
    have a1 := h (v, true)
    have a2 := h (v, false)
    have a3 := h (K.next.symm (v, true))
    have a4 := h (K.next.symm (v, false))
    cases hs : K.sign v
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners' v hs
      rw [c1, c2] at a1; rw [c3, c4] at a3
      cases b
      · tauto
      · rw [c3, c2]; tauto
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners v hs
      rw [c1, c2] at a1; rw [c3, c4] at a3
      cases b
      · tauto
      · rw [c3, c2]; tauto
  have all := K.along (S := fun p => S (K.side p true)) fun p => by
    have := step (K.next p)
    rwa [Equiv.symm_apply_apply] at this
  have red : ∀ r, ∃ p, S r ↔ S (K.side p true) := fun r => by
    induction r using Quot.ind with
    | _ a =>
      obtain ⟨p, l⟩ := a
      cases l
      · exact ⟨p, h p⟩
      · exact ⟨p, Iff.rfl⟩
  obtain ⟨p, hp⟩ := red r
  obtain ⟨q, hq⟩ := red r'
  rw [hp, hq]; exact all p q

open Classical in
/-- The number of pieces that leave `v`, minus the number of those that arrive. -/
noncomputable def ends : Matrix V (V × Bool) ℚ := fun v p =>
  (if p.1 = v then 1 else 0) - if (K.next p).1 = v then 1 else 0

lemma ends_apply (g : V × Bool → ℚ) (v : V) : (K.ends.mulVec g) v =
    g (v, true) + g (v, false) - (g (K.next.symm (v, true)) + g (K.next.symm (v, false))) := by
  classical
  have one : ∀ g : V × Bool → ℚ, ∑ p : V × Bool, (if p.1 = v then (1:ℚ) else 0) * g p =
      g (v, true) + g (v, false) := fun g => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  change ∑ p, ((if p.1 = v then (1:ℚ) else 0) - if (K.next p).1 = v then 1 else 0) * g p = _
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [one, ← Equiv.sum_comp K.next.symm fun p => (if (K.next p).1 = v then (1:ℚ) else 0) * g p]
  simp only [Equiv.apply_symm_apply]
  rw [one fun p => g (K.next.symm p)]

/-- The rank of a map whose kernel consists of constant functions. -/
lemma rank_bound {A W : Type} [Fintype A] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (L : (A → ℚ) →ₗ[ℚ] W) (h : ∀ f, L f = 0 → ∀ a b, f a = f b) :
    Fintype.card A ≤ Module.finrank ℚ L.range + 1 := by
  have h1 := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℚ L.ker ≤ 1 := by
    refine finrank_le_one_iff.mpr ?_
    by_cases hz : ∀ f : L.ker, f = 0
    · exact ⟨0, fun w => ⟨0, by rw [hz w, smul_zero]⟩⟩
    · push Not at hz
      obtain ⟨f, hf⟩ := hz
      obtain ⟨a, ha⟩ : ∃ a, f.1 a ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hf (Subtype.ext (funext hc))
      refine ⟨f, fun w => ⟨w.1 a / f.1 a, Subtype.ext (funext fun b => ?_)⟩⟩
      change w.1 a / f.1 a * f.1 b = w.1 b
      rw [h f.1 f.2 b a, div_mul_cancel₀ _ ha]
      exact h w.1 w.2 a b
  omega

/-- The heights: crossing a strand from its right side to its left side increases the height by one. They
exist by Euler's formula. -/
theorem heights : ∃ h : Region K.next K.sign → ℤ, ∀ p, h (K.side p true) = h (K.side p false) + 1 := by
  classical
  have : Finite (Region K.next K.sign) := Quot.finite _
  let _ : Fintype (Region K.next K.sign) := Fintype.ofFinite _
  let δ : (Region K.next K.sign → ℚ) →ₗ[ℚ] (V × Bool → ℚ) :=
    { toFun := fun h p => h (K.side p true) - h (K.side p false)
      map_add' := fun f g => by ext p; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have le : δ.range ≤ K.ends.mulVecLin.ker := by
    rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext v
    rw [ends_apply]
    change (h _ - h _) + (h _ - h _) - ((h _ - h _) + (h _ - h _)) = 0
    cases hs : K.sign v
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners' v hs
      rw [c1, c2, c3, c4]; ring
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners v hs
      rw [c1, c2, c3, c4]; ring
  -- Euler's formula compares the dimensions
  have r1 : Fintype.card V + 2 ≤ Module.finrank ℚ δ.range + 1 := by
    rw [← K.planar, Nat.card_eq_fintype_card]
    refine rank_bound δ fun f hf r r' => ?_
    refine ((K.connected (S := fun s => f s = f r') fun p => ?_) r r').mpr rfl
    have : f (K.side p true) - f (K.side p false) = 0 := congrFun hf p
    rw [sub_eq_zero.mp this]
  have r2 : Fintype.card V ≤ Module.finrank ℚ K.ends.transpose.mulVecLin.range + 1 := by
    refine rank_bound _ fun k hk a b => ?_
    have hk' : ∀ p, k p.1 = k (K.next p).1 := fun p => by
      have := congrFun hk p
      rw [Matrix.mulVecLin_apply] at this
      change ∑ v, ((if p.1 = v then (1:ℚ) else 0) - if (K.next p).1 = v then 1 else 0) * k v = 0 at this
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at this
      linarith
    exact ((K.along (S := fun p => k p.1 = k b) fun p => by rw [hk' p]) (a, true) (b, true)).mpr rfl
  have r3 : Module.finrank ℚ K.ends.transpose.mulVecLin.range = Module.finrank ℚ K.ends.mulVecLin.range := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact K.ends.rank_transpose
  have r4 := K.ends.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool] at r4
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have one : (fun _ => 1 : V × Bool → ℚ) ∈ K.ends.mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext v
    rw [ends_apply]; norm_num
  rw [← eq] at one
  obtain ⟨h, hh⟩ := one
  have hh : ∀ p, h (K.side p true) - h (K.side p false) = 1 := fun p => congrFun hh p
  -- the values differ by integers
  obtain ⟨v₀⟩ := K.nonempty
  let r₀ := K.side (v₀, true) true
  have int : ∀ r, ∃ z : ℤ, h r - h r₀ = z := fun r => by
    refine ((K.connected (S := fun s => ∃ z : ℤ, h s - h r₀ = z) fun p => ?_) r r₀).mpr ⟨0, by simp⟩
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z + 1, by push_cast; linarith [hh p]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z - 1, by push_cast; linarith [hh p]⟩
  choose z hz using int
  refine ⟨z, fun p => ?_⟩
  have : (z (K.side p true) : ℚ) = z (K.side p false) + 1 := by rw [← hz, ← hz]; linarith [hh p]
  exact_mod_cast this

/-! Arcs -/

/-- A piece that ends at an upper passage continues in the same arc. -/
inductive Continues (next : Equiv.Perm (V × Bool)) : V × Bool → V × Bool → Prop
  | up (p : V × Bool) (h : (next p).2 = true) : Continues next p (next p)

/-- The arcs, from one lower passage to the next one. -/
abbrev Arc := Quot (Continues K.next)
def arc (p : V × Bool) : K.Arc := Quot.mk _ p

/-- The arc that starts at the lower passage of `v`. -/
def start (v : V) : K.Arc := K.arc (v, false)

lemma arc_over (v : V) : K.arc (K.next.symm (v, true)) = K.arc (v, true) := by
  have := Quot.sound (Continues.up (next := K.next) (K.next.symm (v, true)) (by simp))
  rwa [Equiv.apply_symm_apply] at this

/-- Going backwards from a piece one comes to a lower passage. -/
lemma back (p : V × Bool) : ∃ n : ℕ, ((K.next.symm ^ n) p).2 = false := by
  obtain ⟨v⟩ := K.nonempty
  obtain ⟨n, hn⟩ := K.single (v, false) p
  refine ⟨n, ?_⟩
  rw [← hn, ← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, inv_pow, inv_mul_cancel]; rfl

/-- The lower passage where the arc of a piece starts. -/
noncomputable def origin (p : V × Bool) : V := ((K.next.symm ^ Nat.find (K.back p)) p).1

lemma origin_under (v : V) : K.origin (v, false) = v := by
  have : Nat.find (K.back (v, false)) = 0 := (Nat.find_eq_zero _).mpr rfl
  simp [origin, this]

lemma origin_over (p : V × Bool) (h : p.2 = true) : K.origin p = K.origin (K.next.symm p) := by
  have h0 : ¬ ((K.next.symm ^ 0) p).2 = false := by simp [h]
  have shift : ∀ n, (K.next.symm ^ (n + 1)) p = (K.next.symm ^ n) (K.next.symm p) := fun n => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have : Nat.find (K.back p) = Nat.find (K.back (K.next.symm p)) + 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [shift]; exact Nat.find_spec (K.back (K.next.symm p)), fun n hn => ?_⟩
    cases n with
    | zero => exact h0
    | succ n => rw [shift]; exact Nat.find_min (K.back (K.next.symm p)) (by omega)
  unfold origin
  rw [this, shift]

/-- There are as many arcs as crossings: each arc starts at one lower passage. -/
noncomputable def arcs : V ≃ K.Arc where
  toFun := K.start
  invFun := Quot.lift K.origin (by
    intro a b h
    induction h with
    | up h => rw [K.origin_over _ h, Equiv.symm_apply_apply])
  left_inv := K.origin_under
  right_inv a := by
    induction a using Quot.ind with
    | _ p =>
      change K.start (K.origin p) = K.arc p
      have key : ∀ n p, ((K.next.symm ^ n) p).2 = false → K.start (K.origin p) = K.arc p := by
        intro n
        induction n with
        | zero =>
          rintro ⟨v, b⟩ h
          obtain rfl : b = false := h
          rw [origin_under]; rfl
        | succ n ih =>
          rintro ⟨v, b⟩ h
          cases b
          · rw [origin_under]; rfl
          · rw [K.origin_over _ rfl, ih _ (by rwa [pow_succ, Equiv.Perm.mul_apply] at h), arc_over]
      obtain ⟨n, hn⟩ := K.back p
      exact key n p hn

/-- The upper arc `x`, the arc `y` where the lower strand comes from, and the arc `z` where it goes on. -/
def upper (v : V) : K.Arc := K.arc (v, true)
def incoming (v : V) : K.Arc := K.arc (K.next.symm (v, false))

/-- The diagram in the model of `Knots.Diagram`: the list of its crossings. -/
noncomputable def code : Code K.Arc := Finset.univ.toList.map fun v =>
  .cross (K.sign v) (wire (K.upper v)) (wire (K.incoming v)) (wire (K.start v))

end KnotDiagram
end Arche.Lessons.Cells.KnotPlane
