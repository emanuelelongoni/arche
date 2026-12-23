import Arche.Lessons.Quivers.Shared

/-! Four lines in a plane: a one-parameter family of indecomposable representations. -/

namespace Arche.Lessons.Quivers.FourLines

open Rep

universe u
variable {K : Type u} [Field K]

/-- The quiver with the vertices `0, …, 4` and an arrow `i → 0` for `i = 1, …, 4`. -/
@[reducible] def star : Quiv (Fin 5) (Fin 4) := ⟨Fin.succ, fun _ => 0⟩

/-- The generators of the four lines. -/
def gen (l : K) : Fin 4 → K × K := ![(1, 0), (0, 1), (1, 1), (1, l)]

/-- The whole plane at the vertex `0` and the four lines at the others. -/
def space (l : K) : Fin 5 → Submodule K (K × K) := Fin.cons ⊤ fun a => K ∙ gen l a

/-- The representation `V(l)`, with the inclusions as maps. -/
def V (l : K) : Rep K star := ofSub (space l) fun _ => le_top

lemma reach (P : Fin 5 → Prop) (h0 : P 0) (h : ∀ a : Fin 4, P 0 → P a.succ) : ∀ i, P i :=
  Fin.cases h0 fun a => h a h0

/-- Step 1 in coordinates: a linear bijection that preserves the first three lines is a multiple
of the identity, and sends the fourth line of `l` to the one of `m` only for `l = m`. -/
lemma eq_of_lines {l m : K} (g : (K × K) ≃ₗ[K] K × K) (h : ∀ a, g (gen l a) ∈ K ∙ gen m a) :
    l = m := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h 0)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h 1)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h 2)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (h 3)
  simp only [gen, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at ha hb hc hd
  -- `g (x, y) = (a x, b y)`
  have hg (x y : K) : g (x, y) = (a * x, b * y) := by
    have : ((x, y) : K × K) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, ← ha, ← hb]
    simp [mul_comm]
  rw [hg] at hc hd
  simp only [mul_one, Prod.mk.injEq] at hc hd
  have hab : a = b := hc.1.symm.trans hc.2
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : g (1, 0) = 0 := by rw [← ha]; rfl
    have := congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff g).1 this)
    exact one_ne_zero this
  have := hd.2
  rw [hd.1, ← hab] at this
  exact (mul_left_cancel₀ ha0 this).symm

/-- Step 2 in coordinates: if the plane is a direct sum such that each of the first three lines
lies in one of the summands, one summand is `0`. -/
lemma trivial_of_lines (l : K) {X Y : Submodule K (K × K)} (hc : IsCompl X Y)
    (h : ∀ a, gen l a ∈ X ∨ gen l a ∈ Y) : X = ⊥ ∨ Y = ⊥ := by
  -- two different lines among the first three span the plane
  have two (Z : Submodule K (K × K)) : (gen l 0 ∈ Z ∧ gen l 1 ∈ Z) ∨ (gen l 0 ∈ Z ∧ gen l 2 ∈ Z) ∨
      (gen l 1 ∈ Z ∧ gen l 2 ∈ Z) → Z = ⊤ := by
    simp only [gen, Matrix.cons_val]
    intro hZ
    have : (1, 0) ∈ Z ∧ (0, 1) ∈ Z := by
      rcases hZ with h | ⟨h, g⟩ | ⟨h, g⟩
      · exact h
      · exact ⟨h, by simpa using Z.sub_mem g h⟩
      · exact ⟨by simpa using Z.sub_mem g h, h⟩
    rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have e : ((x, y) : K × K) = x • (1, 0) + y • (0, 1) := by simp
    rw [e]
    exact Z.add_mem (Z.smul_mem _ this.1) (Z.smul_mem _ this.2)
  have hX : X = ⊤ → Y = ⊥ := fun e => by simpa [e] using hc.inf_eq_bot
  have hY : Y = ⊤ → X = ⊥ := fun e => by simpa [e] using hc.inf_eq_bot
  have := two X
  have := two Y
  have := h 0
  have := h 1
  have := h 2
  tauto

/-- Step 1. -/
theorem eq_of_iso {l m : K} (h : (V l).Iso (V m)) : l = m := by
  obtain ⟨g, hg⟩ := ofSub_iso 0 (fun P h0 h => reach P h0 h) rfl rfl h
  exact eq_of_lines g fun a => hg a.succ _ (Submodule.mem_span_singleton_self _)

/-- Step 2. -/
theorem indec (l : K) : (V l).Indec := by
  refine indec_of_sub ?_ fun T U hT hU h => ?_
  · intro z
    have : (⟨(1, 0), trivial⟩ : (⊤ : Submodule K (K × K))) = ⟨0, trivial⟩ :=
      (z 0).elim _ _
    exact one_ne_zero (congrArg (fun x : (⊤ : Submodule K (K × K)) => x.1.1) this)
  · obtain ⟨X, Y, hc, hl, hX, hY⟩ := ofSub_compl 0 (fun P h0 h => reach P h0 h) rfl T U hT hU h
    exact (trivial_of_lines l hc fun a => hl a.succ _ rfl).imp hX hY

/-- Certifies `ring.quivers.four-lines.proof`: every `V(l)` is indecomposable, and `V(l) ≅ V(m)`
only for `l = m`. -/
theorem four_lines : (∀ l : K, (V l).Indec) ∧ ∀ l m : K, (V l).Iso (V m) → l = m :=
  ⟨indec, fun _ _ => eq_of_iso⟩

end Arche.Lessons.Quivers.FourLines
