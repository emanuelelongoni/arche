import Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Iso

open Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

variable {r s : ℕ}

private def bit (i : Fin r) : V r := Pi.single i 1

private lemma diag (i : Fin r) :
    input (bit i) (bit i) = Pi.single (Sum.inl i : Idx r) 1 := by
  funext k
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
  | inr p =>
    have := p.property
    simp [input, bit, Pi.single_apply]
    grind

private lemma above (p : Pair r) :
    input (bit p.val.1) (bit p.val.2) = 0 := by
  funext k
  have := p.property
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
    grind
  | inr q =>
    have hq := q.property
    simp [input, bit, Pi.single_apply]
    grind

private lemma below (p : Pair r) :
    input (bit p.val.2) (bit p.val.1) = Pi.single (Sum.inr p : Idx r) 1 := by
  funext k
  have := p.property
  cases k with
  | inl j =>
    simp [input, bit, Pi.single_apply]
    grind
  | inr q =>
    have he : q = p ↔ q.val.1 = p.val.1 ∧ q.val.2 = p.val.2 :=
      Subtype.ext_iff.trans Prod.ext_iff
    simp [input, bit, Pi.single_apply, he]
    grind

private lemma generate (P : (Idx r → ZMod 2) → Prop) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hd : ∀ v, P (input v v)) :
    ∀ x, P x := by
  have hb (i : Idx r) : P (Pi.single i 1) := by
    cases i with
    | inl i => rw [← diag]; apply hd
    | inr p =>
      let a := bit p.val.1
      let b := bit p.val.2
      have hh := ha _ _ (ha _ _ (hd (a+b)) (hd a)) (hd b)
      rw [left, right, right, show input a b = 0 from above p, add_zero,
        show input b a = Pi.single (Sum.inr p : Idx r) 1 from below p] at hh
      convert hh using 1
      conv_rhs => rw [add_right_comm (input a a), twice, zero_add, add_assoc, twice, add_zero]
  intro x
  have hs (t : Finset (Idx r)) : P (∑ i ∈ t, Pi.single i (x i)) := by
    induction t using Finset.induction_on with
    | empty => simpa
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      refine ha _ _ ?_ ih
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x i) with h|h
      · simpa [h] using h0
      · rw [h]; exact hb i
  have hx : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx]
  exact hs _

def lamps (f : Rule r s) (w : V s) : G f := ⟨0,w⟩

lemma lamp_add (f : Rule r s) (u v : V s) :
    lamps f (u+v) = lamps f u * lamps f v := by
  apply G.ext <;> simp [lamps]

lemma sq (f : Rule r s) (x : G f) :
    x*x = lamps f (f (input x.fst x.fst)) := by
  apply G.ext <;> simp [lamps, twice]

def squares (f : Rule r s) : Submonoid (G f) :=
  Submonoid.closure (Set.range fun x : G f => x*x)

lemma lamp_of_mem {f : Rule r s} {x : G f} (h : x ∈ squares f) :
    x.fst = 0 := by
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    simp [twice]
  | one => rfl
  | mul x y _ _ hx hy => simp [hx,hy]

lemma mem_of_lamp (f : Full r s) (w : V s) : lamps f.val w ∈ squares f.val := by
  obtain ⟨x,rfl⟩ := f.property w
  refine generate (fun y => lamps f.val (f.val y) ∈ squares f.val) ?_ ?_ ?_ x
  · rw [map_zero]; exact (squares f.val).one_mem
  · intro a b ha hb
    rw [map_add, lamp_add]
    exact (squares _).mul_mem ha hb
  · intro v
    exact Submonoid.subset_closure ⟨⟨v,0⟩, sq f.val _⟩

theorem inside (f : Full r s) (x : G f.val) :
    x ∈ squares f.val ↔ x.fst = 0 := by
  refine ⟨lamp_of_mem, fun h => ?_⟩
  rw [show x = lamps f.val x.snd from G.ext h rfl]
  exact mem_of_lamp _ _

variable {f g : Full r s}

lemma map_lamp (e : G f.val ≃* G g.val) (w : V s) : (e (lamps f.val w)).fst = 0 := by
  have hh (x : G f.val) (h : x ∈ squares f.val) : (e x).fst = 0 := by
    induction h using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      simp [twice]
    | one => simp
    | mul x y _ _ hx hy => simp [hx,hy]
  exact hh _ (mem_of_lamp f w)

lemma fst_image (e : G f.val ≃* G g.val) (x : G f.val) :
    (e x).fst = (e ⟨x.fst,0⟩).fst := by
  have h : (⟨x.fst,0⟩ : G f.val) * lamps f.val x.snd = x := by
    apply G.ext <;> simp [lamps]
  exact (congrArg (fun y => (e y).fst) h).symm.trans (by
    simp only [map_mul, fst_mul, map_lamp, add_zero])

def switches (e : G f.val ≃* G g.val) : V r →+ V r where
  toFun v := (e ⟨v,0⟩).fst
  map_zero' := by change (e 1).fst = 0; simp
  map_add' u v := by
    have h := fst_image e ((⟨u,0⟩ : G f.val) * ⟨v,0⟩)
    rw [map_mul, fst_mul] at h
    exact h.symm

def lights (e : G f.val ≃* G g.val) : V s →+ V s where
  toFun w := (e (lamps f.val w)).snd
  map_zero' := by change (e 1).snd = 0; simp
  map_add' u v := by simp only [lamp_add, map_mul, snd_mul, map_lamp, zero_left, map_zero, add_zero]

lemma switches_inj (e : G f.val ≃* G g.val) : Function.Injective (switches e) := by
  apply Function.LeftInverse.injective (g := switches e.symm)
  intro x
  have h := fst_image e.symm (e ⟨x,0⟩)
  rw [e.symm_apply_apply] at h
  exact h.symm

lemma lights_inj (e : G f.val ≃* G g.val) : Function.Injective (lights e) := by
  intro u v h
  have he := e.injective (G.ext ((map_lamp e u).trans (map_lamp e v).symm) h)
  exact congrArg G.snd he


noncomputable def coords (e : G f.val ≃* G g.val) :
    (V r ≃ₗ[ZMod 2] V r) × (V s ≃ₗ[ZMod 2] V s) :=
  (LinearEquiv.ofBijective ((switches e).toZModLinearMap 2)
    ⟨switches_inj e, Finite.surjective_of_injective (switches_inj e)⟩,
   LinearEquiv.ofBijective ((lights e).toZModLinearMap 2)
    ⟨lights_inj e, Finite.surjective_of_injective (lights_inj e)⟩)

lemma square_image (e : G f.val ≃* G g.val) (v : V r) :
    (coords e).2 (f.val (input v v)) =
      g.val (input ((coords e).1 v) ((coords e).1 v)) := by
  let x : G f.val := ⟨v,0⟩
  have he := map_mul e x x
  rw [sq, sq] at he
  exact congrArg G.snd he

lemma recover {k : Full r s} (e : G f.val ≃* G g.val) (d : G k.val ≃* G g.val)
    (h : coords e = coords d) : f = k := by
  apply Subtype.ext
  apply LinearMap.ext
  refine generate (fun x => f.val x = k.val x) (by simp) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro v
    apply (coords d).2.injective
    have hh := square_image e v
    rw [h] at hh
    exact hh.trans (square_image d v).symm

theorem embedding (f : Full r s) :
    Nonempty ({g : Full r s // Nonempty (G g.val ≃* G f.val)} ↪
      ((V r ≃ₗ[ZMod 2] V r) × (V s ≃ₗ[ZMod 2] V s))) := by
  refine ⟨⟨fun g => coords (Classical.choice g.property), ?_⟩⟩
  intro x y h
  exact Subtype.ext (recover (Classical.choice x.property) (Classical.choice y.property) h)

end Arche.Lessons.Astra.ClaimsSmallGroups1.Iso
