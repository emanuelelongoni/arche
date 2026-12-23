import Arche.Lessons.Sheaves.Cech

/-! Auxiliary lemmas for the certificates of this folder: cochains with values in a sheaf of
functions, seen at one point. -/

namespace Arche.Lessons.Sheaves
open TopologicalSpace Equiv

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Fin m → Opens X} {A : Type} [AddCommGroup A]
  {P : LocalCondition X A} {n : ℕ}

/-- The values at the point `x` of a family of functions, `0` where they are not defined. -/
noncomputable def val (f : ∀ i : Fin n → Fin m, (functions P).sec (inter U i)) (x : X)
    (i : Fin n → Fin m) : A := by
  classical exact if h : x ∈ inter U i then (f i).1 ⟨x, h⟩ else 0

lemma val_of_mem (f : ∀ i : Fin n → Fin m, (functions P).sec (inter U i)) {x : X}
    {i : Fin n → Fin m} (h : x ∈ inter U i) : val f x i = (f i).1 ⟨x, h⟩ := dite_eq_left h

lemma val_of_notMem (f : ∀ i : Fin n → Fin m, (functions P).sec (inter U i)) {x : X}
    {i : Fin n → Fin m} (h : x ∉ inter U i) : val f x i = 0 := dite_eq_right h

lemma mem_inter_comp {i : Fin n → Fin m} (s : Perm (Fin n)) {x : X} :
    x ∈ inter U (i ∘ s) ↔ x ∈ inter U i :=
  ⟨fun h => inter_comp_le U i s h, fun h => mem_inter.2 fun _ => mem_inter.1 h _⟩

/-- A family of functions is a cochain iff its values at each point alternate. -/
lemma mem_C_iff_val (f : ∀ i : Fin (n + 1) → Fin m, (functions P).sec (inter U i)) :
    f ∈ C (functions P) U n ↔ ∀ x, Alt (val f x) := by
  constructor
  · intro hf x
    refine ⟨fun i a b h => ?_, fun i a b h e => ?_⟩
    · by_cases hx : x ∈ inter U i
      · rw [val_of_mem f hx, val_of_mem f ((mem_inter_comp _).2 hx), hf.1 i a b h]; rfl
      · rw [val_of_notMem f hx, val_of_notMem f fun h' => hx ((mem_inter_comp _).1 h'), neg_zero]
    · by_cases hx : x ∈ inter U i
      · rw [val_of_mem f hx, hf.2 i a b h e]; rfl
      · exact val_of_notMem f hx
  · intro hf
    refine ⟨fun i a b h => Subtype.ext (funext fun x => ?_),
      fun i a b h e => Subtype.ext (funext fun x => ?_)⟩
    · have := (hf x.1).1 i a b h
      rwa [val_of_mem f x.2, val_of_mem f ((mem_inter_comp _).1 x.2)] at this
    · have := (hf x.1).2 i a b h e
      rwa [val_of_mem f x.2] at this

/-- The value of `δ f` at a point is the alternating sum of the values of `f`. -/
lemma δ_val (f : C (functions P) U n) {i : Fin (n + 2) → Fin m} (x : inter U i) :
    ((δ (functions P) U n f).1 i).1 x = altSum (val f.1 x.1) i := by
  have h : ((δ (functions P) U n f).1 i).1 x = ∑ k : Fin (n + 2),
      (((-1 : ℤ) ^ (k : ℕ) • (functions P).res (inter_removeNth_le U i k)
        (f.1 (k.removeNth i)) : (functions P).sec (inter U i))).1 x := by
    rw [δ_apply]
    let ev : (functions P).sec (inter U i) →+ A := AddMonoidHom.mk' (fun g => g.1 x) fun _ _ => rfl
    exact map_sum ev _ _
  rw [h, altSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_of_mem f.1 (inter_removeNth_le U i k x.2)]
  rfl

end Arche.Lessons.Sheaves
