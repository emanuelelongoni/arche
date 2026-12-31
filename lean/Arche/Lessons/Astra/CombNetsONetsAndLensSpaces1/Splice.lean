import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Blocks

/-! Compare two trips sharing an initial segment. The two products agree except for
swaps at the joins. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Splice

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {x y a c : V} {s t r : List V} {L : Subgroup (Perm V)}

lemma splice (h : c ∉ x :: s) :
    ((x :: s) ++ c :: t).formPerm = swap x c * (x :: s).formPerm * (c :: t).formPerm := by
  induction s generalizing x with
  | nil => simp
  | cons y s ih =>
    obtain ⟨cx,hy⟩ := not_or.mp (mt List.mem_cons.mpr h)
    have cy := (not_or.mp (mt List.mem_cons.mpr hy)).1
    rw [List.cons_append, List.cons_append, List.formPerm_cons_cons x y (s ++ c :: t),
      ← List.cons_append, ih hy,
      ← mul_assoc, ← mul_assoc, mul_swap_eq_swap_mul, swap_apply_right,
      swap_apply_of_ne_of_ne cx cy, List.formPerm_cons_cons]
    simp only [mul_assoc]

lemma apart (h : ∀ a ∈ s, a ∉ t) : Commute s.formPerm t.formPerm := by
  apply Perm.Disjoint.commute
  intro x
  by_cases hx : x ∈ s
  · exact Or.inr (List.formPerm_apply_of_notMem (h x hx))
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

lemma product {p q r : Perm V} (hx : r x = x) (hy : p x = y)
    (pa : p a = a) (ra : r a = a) (rp : Commute r p) :
    (swap x c * p * r) * (swap x a * p * q) =
      swap x c * swap y a * (p * p * r * q) := by
  have cross : (p * r) * swap x a = swap y a * (p * r) := by
    rw [mul_swap_eq_swap_mul, mul_apply, mul_apply, hx, hy, ra, pa]
  calc
    _ = swap x c * ((p * r) * swap x a) * (p * q) := by simp only [mul_assoc]
    _ = swap x c * swap y a * (p * (r * p) * q) := by rw [cross]; simp only [mul_assoc]
    _ = _ := by rw [rp.eq]; simp only [mul_assoc]

omit [DecidableEq V] in
lemma comm {p q t : Perm V} (hp : p ∈ L) (hq : q ∈ L) {u v : Perm V}
    (h₁ : q * p = u * t) (h₂ : p * q = v * t) : u * v⁻¹ ∈ L := by
  have h := L.mul_mem (L.mul_mem hq hp) (L.inv_mem (L.mul_mem hp hq))
  rwa [h₁,h₂,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at h

lemma double {x y a c : V} (h : [x,y,a,c].Nodup) :
    (swap x c * swap y a) * (swap x a * swap y c)⁻¹ = swap a c * swap x y := by
  simp at h
  ext t
  simp only [mul_inv_rev,swap_inv,Perm.mul_apply,swap_apply_def]
  grind

/-- If the short way is the direct edge the commutator is already a three-cycle. -/
lemma direct (hd : ((x :: y :: s) ++ c :: r).Nodup)
    (hp : (x :: y :: s).formPerm ∈ L) (hq : ((x :: y :: s) ++ c :: r).formPerm ∈ L) :
    cyc x c y ∈ L := by
  have nd := (List.nodup_append.mp hd).1
  have sep (z) (hz : z ∈ x :: y :: s) : z ∉ c :: r :=
    fun h => (List.nodup_append.mp hd).2.2 z hz z h rfl
  have cf : c ∉ x :: y :: s := fun h => sep _ h List.mem_cons_self
  let p := (x :: y :: s).formPerm
  let f := (c :: r).formPerm
  have pf : p * f = f * p := (apart sep).eq
  have py : p x = y := List.formPerm_apply_head _ _ _ nd
  have pc : p c = c := List.formPerm_apply_of_notMem cf
  rw [splice cf] at hq
  have e₁ : (swap x c * p * f) * p = swap x c * (p * f * p) := by simp only [mul_assoc]
  have e₂ : p * (swap x c * p * f) = swap y c * (p * f * p) := by
    calc
      _ = p * swap x c * (p * f) := by simp only [mul_assoc]
      _ = (swap y c * p) * (f * p) := by rw [mul_swap_eq_swap_mul,py,pc,pf]
      _ = _ := by simp only [mul_assoc]
  have m := comm hp hq e₁ e₂
  rw [swap_inv, swap_comm y c] at m
  exact m

lemma commutator (hd : ((x :: y :: s) ++ (a :: t) ++ (c :: r)).Nodup)
    (hp : ((x :: y :: s) ++ (a :: t)).formPerm ∈ L)
    (hq : ((x :: y :: s) ++ (c :: r)).formPerm ∈ L) :
    swap a c * swap x y ∈ L := by
  let p := (x :: y :: s).formPerm
  let q := (a :: t).formPerm
  let f := (c :: r).formPerm
  have nd := (List.nodup_append.mp (List.nodup_append.mp hd).1).1
  simp [List.nodup_append] at hd
  have hx : x ∉ c :: r := by simp; grind
  have ax : x ∉ a :: t := by simp; grind
  have cs : c ∉ x :: y :: s := by simp; grind
  have as' : a ∉ x :: y :: s := by simp; grind
  have ac : a ∉ c :: r := by simp; grind
  have ca : c ∉ a :: t := by simp; grind
  have fp : Commute f p := apart (by simp; grind)
  have qp : Commute q p := apart (by simp; grind)
  have qf : Commute q f := apart (by simp; grind)
  have py : p x = y := List.formPerm_apply_head _ _ _ nd
  rw [splice as'] at hp
  rw [splice cs] at hq
  have e₁ := product (p := p) (q := q) (r := f) (c := c) (List.formPerm_apply_of_notMem hx)
    py (List.formPerm_apply_of_notMem as') (List.formPerm_apply_of_notMem ac) fp
  have e₂ := product (p := p) (q := f) (r := q) (c := a) (List.formPerm_apply_of_notMem ax)
    py (List.formPerm_apply_of_notMem cs) (List.formPerm_apply_of_notMem ca) qp
  rw [mul_assoc (p * p),qf.eq, ← mul_assoc (p * p)] at e₂
  have m := comm hp hq e₁ e₂
  rwa [double (by simp; grind)] at m

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Splice
