import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic

/-! The polynomial `s_λ(x_1, …, x_m)` of comb.tableaux.schur, as a sum over Mathlib's semistandard
tableaux. Rows, columns and entries are numbered from `0`, so the entries lie in `{0, …, m-1}`. -/

namespace Arche.Lessons.TableauxAndPaths.SchurDefinition
open MvPolynomial

/-- The semistandard tableaux of the shape `lam` with entries in `{0, …, m-1}`. -/
def Tableau (lam : YoungDiagram) (m : ℕ) :=
  {T : SemistandardYoungTableau lam // ∀ i j, (i, j) ∈ lam → T i j < m}

namespace Tableau
variable {lam : YoungDiagram} {m : ℕ}

/-- The entry of a box, as the index of a variable. -/
def entry (T : Tableau lam m) (b : lam.cells) : Fin m :=
  ⟨T.val b.val.1 b.val.2, T.property _ _ ((lam.mem_cells _).mp b.property)⟩

@[simp] lemma entry_val (T : Tableau lam m) (b : lam.cells) :
    (T.entry b : ℕ) = T.val b.val.1 b.val.2 := rfl

lemma entry_injective : Function.Injective (entry : Tableau lam m → lam.cells → Fin m) := by
  intro T S h
  apply Subtype.ext
  ext i j
  by_cases hb : (i, j) ∈ lam
  · exact congrArg Fin.val (congrFun h ⟨(i, j), (lam.mem_cells _).mpr hb⟩)
  · rw [T.val.zeros hb, S.val.zeros hb]

instance : Finite (Tableau lam m) := Finite.of_injective _ entry_injective
noncomputable instance : Fintype (Tableau lam m) := Fintype.ofFinite _

/-- A tableau from its entries on the boxes. -/
def ofEntries (e : lam.cells → Fin m)
    (row : ∀ i c d (hc : (i, c) ∈ lam.cells) (hd : (i, d) ∈ lam.cells),
      c < d → e ⟨_, hc⟩ ≤ e ⟨_, hd⟩)
    (col : ∀ i k c (hi : (i, c) ∈ lam.cells) (hk : (k, c) ∈ lam.cells),
      i < k → e ⟨_, hi⟩ < e ⟨_, hk⟩) : Tableau lam m :=
  ⟨{ entry := fun i j => if h : (i, j) ∈ lam.cells then (e ⟨_, h⟩ : ℕ) else 0
     row_weak' := by
       intro i c d lt hd
       have hd' := (lam.mem_cells _).mpr hd
       have hc' := (lam.mem_cells _).mpr (lam.up_left_mem le_rfl lt.le hd)
       simpa only [hc', hd', dite_true, Fin.val_fin_le] using row i c d hc' hd' lt
     col_strict' := by
       intro i k c lt hk
       have hk' := (lam.mem_cells _).mpr hk
       have hi' := (lam.mem_cells _).mpr (lam.up_left_mem lt.le le_rfl hk)
       simpa only [hi', hk', dite_true, Fin.val_fin_lt] using col i k c hi' hk' lt
     zeros' := by
       intro i j h
       simp [h] },
   by
     intro i j h
     have h' := (lam.mem_cells _).mpr h
     change (if h : (i, j) ∈ lam.cells then (e ⟨_, h⟩ : ℕ) else 0) < m
     rw [dite_eq_left h']
     exact (e _).isLt⟩

@[simp] lemma entry_ofEntries (e : lam.cells → Fin m) (row col) (b : lam.cells) :
    (ofEntries e row col).entry b = e b := by
  apply Fin.ext
  change (if h : (b.val.1, b.val.2) ∈ lam.cells then (e ⟨_, h⟩ : ℕ) else 0) = _
  rw [dite_eq_left b.property]

end Tableau

/-- The product `x^T` of the variables over all entries of `T`. -/
noncomputable def monomialOf (R : Type*) [CommSemiring R] {lam : YoungDiagram} {m : ℕ}
    (T : Tableau lam m) : MvPolynomial (Fin m) R := ∏ b : lam.cells, X (T.entry b)

/-- comb.tableaux.schur, the definition: `s_λ(x_1, …, x_m) = ∑_T x^T`. -/
noncomputable def schur (R : Type*) [CommSemiring R] (lam : YoungDiagram) (m : ℕ) :
    MvPolynomial (Fin m) R := ∑ T : Tableau lam m, monomialOf R T

end Arche.Lessons.TableauxAndPaths.SchurDefinition
