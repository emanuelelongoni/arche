import Arche.Lessons.PermutationGroups.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Jordan's theorem on primitive groups with a transposition or a 3-cycle. -/

namespace Arche.Lessons.PermutationGroups.Jordan

open MulAction Equiv Equiv.Perm Arche.Lessons.PermutationGroups.Defs

variable {X : Type*} [DecidableEq X]

/-- The 3-cycle `(x y z)`, which sends `x` to `y`, `y` to `z` and `z` to `x` (for three
different points). -/
def cyc (x y z : X) : Perm X := swap x y * swap y z

lemma cyc_fst {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) : cyc x y z x = y := by
  simp [cyc, swap_apply_of_ne_of_ne hxy hxz]

lemma cyc_snd {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z) : cyc x y z y = z := by
  simp [cyc, swap_apply_of_ne_of_ne hxz.symm hyz.symm]

lemma cyc_trd (x y z : X) : cyc x y z z = x := by simp [cyc]

lemma cyc_other {x y z w : X} (hx : w ≠ x) (hy : w ≠ y) (hz : w ≠ z) : cyc x y z w = w := by
  simp [cyc, swap_apply_of_ne_of_ne hy hz, swap_apply_of_ne_of_ne hx hy]

/-- Conjugation relabels: `g (x y z) g⁻¹ = (gx gy gz)`. -/
lemma conj_cyc (g : Perm X) (x y z : X) : g * cyc x y z * g⁻¹ = cyc (g x) (g y) (g z) := by
  simp only [cyc, swap_apply_apply]; group

lemma cyc_rotate {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    cyc x y z = cyc y z x := by
  ext w
  by_cases h1 : w = x
  · subst h1; rw [cyc_fst hxy hxz, cyc_trd]
  by_cases h2 : w = y
  · subst h2; rw [cyc_snd hxz hyz, cyc_fst hyz hxy.symm]
  by_cases h3 : w = z
  · subst h3; rw [cyc_trd, cyc_snd hxy.symm hxz.symm]
  rw [cyc_other h1 h2 h3, cyc_other h2 h3 h1]

/-- `(x y z)⁻¹ = (y x z)`. -/
lemma cyc_inv {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (cyc x y z)⁻¹ = cyc y x z := by
  have h := swap_apply_apply (swap y z) x y
  rw [swap_apply_of_ne_of_ne hxy hxz, swap_apply_left] at h
  rw [cyc_rotate hxy.symm hyz hxz, cyc, cyc, h, swap_comm z y]
  simp

variable {G : Subgroup (Perm X)}

omit [DecidableEq X] in
lemma conj_mem {a b : Perm X} (ha : a ∈ G) (hb : b ∈ G) : a * b * a⁻¹ ∈ G :=
  G.mul_mem (G.mul_mem ha hb) (G.inv_mem ha)

/-- Step 1. The relation "equal or exchanged by a transposition of `G`" is an invariant
equivalence relation, so all transpositions are in `G`. -/
lemma all_swaps [IsPreprimitive G X] {x₀ y₀ : X} (hne : x₀ ≠ y₀) (h₀ : swap x₀ y₀ ∈ G) :
    ∀ x y : X, x ≠ y → swap x y ∈ G := by
  let r : Setoid X :=
    { r := fun x y => x = y ∨ swap x y ∈ G
      iseqv :=
        { refl := fun x => Or.inl rfl
          symm := by
            rintro x y (h | h)
            · exact Or.inl h.symm
            · exact Or.inr (by rwa [swap_comm])
          trans := by
            rintro x y z (rfl | h1) (rfl | h2)
            · exact Or.inl rfl
            · exact Or.inr h2
            · exact Or.inr h1
            · by_cases hxz : x = z
              · exact Or.inl hxz
              by_cases hxy : x = y
              · subst hxy; exact Or.inr h2
              have h := conj_mem h2 h1
              rw [← swap_apply_apply, swap_apply_of_ne_of_ne hxy hxz, swap_apply_left] at h
              exact Or.inr h } }
  have inv : ∀ (g : G) x y, r x y → r (g • x) (g • y) := by
    rintro g x y (h | h)
    · exact Or.inl (by rw [h])
    · refine Or.inr ?_
      have := conj_mem g.2 h
      rwa [← swap_apply_apply] at this
  intro x y hxy
  exact (rel_all (G := G) r inv hne (Or.inr h₀) x y).resolve_left hxy

/-- The relation of Step 2: the points are equal, or a 3-cycle in `G` carries `x` to `y`. -/
def Rel (G : Subgroup (Perm X)) (x y : X) : Prop :=
  x = y ∨ ∃ z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ cyc x y z ∈ G

lemma Rel.symm {x y : X} : Rel G x y → Rel G y x := by
  rintro (h | ⟨z, hxy, hxz, hyz, h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨z, hxy.symm, hyz, hxz, by rw [← cyc_inv hxy hxz hyz]; exact G.inv_mem h⟩

lemma Rel.trans {x y w : X} : Rel G x y → Rel G y w → Rel G x w := by
  rintro (rfl | ⟨z, hxy, hxz, hyz, ha⟩)
  · exact id
  rintro (rfl | ⟨u, hyw, hyu, hwu, hb⟩)
  · exact Or.inr ⟨z, hxy, hxz, hyz, ha⟩
  by_cases hwx : w = x
  · exact Or.inl hwx.symm
  by_cases hwz : w = z
  · -- `(z x y) = a` relates `z` and `x`
    subst hwz
    refine Rel.symm (Or.inr ⟨y, hwx, hyw.symm, hxy, ?_⟩)
    rwa [cyc_rotate hwx hyw.symm hxy]
  · -- `a⁻¹ b a = (x w a⁻¹u)`
    have ex : (cyc x y z)⁻¹ y = x := by rw [inv_eq_iff_eq, cyc_fst hxy hxz]
    have ew : (cyc x y z)⁻¹ w = w := by rw [inv_eq_iff_eq, cyc_other hwx hyw.symm hwz]
    have h := conj_mem (G.inv_mem ha) hb
    rw [conj_cyc, ex, ew] at h
    refine Or.inr ⟨(cyc x y z)⁻¹ u, Ne.symm hwx, ?_, ?_, h⟩
    · exact fun e => hyu ((cyc x y z)⁻¹.injective (ex.trans e))
    · exact fun e => hwu ((cyc x y z)⁻¹.injective (ew.trans e))

/-- Step 2. Any two different points `x`, `y` lie in a 3-cycle `(x y z)` of `G`. -/
lemma some_cyc [IsPreprimitive G X] {x₀ y₀ z₀ : X} (h1 : x₀ ≠ y₀) (h2 : x₀ ≠ z₀) (h3 : y₀ ≠ z₀)
    (h₀ : cyc x₀ y₀ z₀ ∈ G) (x y : X) (hxy : x ≠ y) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ cyc x y z ∈ G := by
  let r : Setoid X := ⟨Rel G, fun _ => Or.inl rfl, Rel.symm, Rel.trans⟩
  have inv : ∀ (g : G) x y, r x y → r (g • x) (g • y) := by
    rintro g x y (h | ⟨z, hxy, hxz, hyz, h⟩)
    · exact Or.inl (by rw [h])
    · refine Or.inr ⟨g • z, ?_, ?_, ?_, ?_⟩
      · exact fun e => hxy (MulAction.injective g e)
      · exact fun e => hxz (MulAction.injective g e)
      · exact fun e => hyz (MulAction.injective g e)
      · have := conj_mem g.2 h
        rwa [conj_cyc] at this
  obtain ⟨z, _, h⟩ :=
    (rel_all (G := G) r inv h1 (Or.inr ⟨z₀, h1, h2, h3, h₀⟩) x y).resolve_left hxy
  exact ⟨z, h⟩

/-- Step 3. Every 3-cycle is in `G`. -/
lemma all_cyc [IsPreprimitive G X] {x₀ y₀ z₀ : X} (h1 : x₀ ≠ y₀) (h2 : x₀ ≠ z₀) (h3 : y₀ ≠ z₀)
    (h₀ : cyc x₀ y₀ z₀ ∈ G) (x y w : X) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    cyc x y w ∈ G := by
  obtain ⟨z, hxz, hyz, ha⟩ := some_cyc h1 h2 h3 h₀ x y hxy
  by_cases hzw : z = w
  · rwa [← hzw]
  obtain ⟨u, hzu, hwu, hc⟩ := some_cyc h1 h2 h3 h₀ z w hzw
  by_cases hux : u = x
  · subst hux
    have e1 : (cyc z w u)⁻¹ u = w := by rw [inv_eq_iff_eq, cyc_snd hzu hwu]
    have e2 : (cyc z w u)⁻¹ y = y := by rw [inv_eq_iff_eq, cyc_other hyz hyw hxy.symm]
    have e3 : (cyc z w u)⁻¹ z = u := by rw [inv_eq_iff_eq, cyc_trd]
    have h := conj_mem (G.inv_mem hc) ha
    rw [conj_cyc, e1, e2, e3] at h
    -- `(w y x)⁻¹ = (x y w)`
    have h' := G.inv_mem h
    rwa [cyc_inv hyw.symm hwu hxy.symm, cyc_rotate hyw hxy.symm hxw.symm,
      cyc_rotate hxw.symm hyw.symm hxy] at h'
  by_cases huy : u = y
  · subst huy
    have e1 : (cyc z w u)⁻¹ u = w := by rw [inv_eq_iff_eq, cyc_snd hzu hwu]
    have e2 : (cyc z w u)⁻¹ x = x := by rw [inv_eq_iff_eq, cyc_other hxz hxw hxy]
    have e3 : (cyc z w u)⁻¹ z = u := by rw [inv_eq_iff_eq, cyc_trd]
    have h := conj_mem (G.inv_mem hc) ha
    rw [conj_cyc, e1, e2, e3] at h
    -- `(x w y)⁻¹ = (x y w)`
    have h' := G.inv_mem h
    rwa [cyc_inv hxw hxy hyw.symm, cyc_rotate hxw.symm hyw.symm hxy] at h'
  · have e1 : cyc z w u x = x := cyc_other hxz hxw (Ne.symm hux)
    have e2 : cyc z w u y = y := cyc_other hyz hyw (Ne.symm huy)
    have h := conj_mem hc ha
    rwa [conj_cyc, e1, e2, cyc_fst hzw hzu] at h

/-- On a finite set Mathlib's 3-cycles are the permutations `(x y z)` with three different
points. -/
lemma isThreeCycle_iff [Fintype X] (σ : Perm X) :
    σ.IsThreeCycle ↔ ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ σ = cyc x y z := by
  constructor
  · intro h
    obtain ⟨a, b, c, -, -, -, hs⟩ := Finset.card_eq_three.1 h.card_supportFinset
    have ha : a ∈ σ.supportFinset := by simp [hs]
    have hn := h.nodup_iff_mem_supportFinset.2 ha
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact ⟨a, σ a, σ (σ a), hn.1.1, hn.1.2, hn.2.1,
      h.eq_swap_mul_swap_iff_mem_supportFinset.2 ha⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [cyc, swap_comm x y]
    exact isThreeCycle_swap_mul_swap_same hxy.symm hyz hxz

/-- grp.permutation-groups.jordan.proof. Let `G` be a group of permutations of `X` that is
primitive. (a) If `G` contains a transposition, it contains all transpositions, and `G = Sym(X)`
if `X` is finite. (b) If `G` contains a 3-cycle, it contains all 3-cycles, and if `X` is finite,
then `Alt(X) ≤ G`, so that `G` is `Alt(X)` or `Sym(X)`. -/
theorem jordan [Nontrivial X] (G : Subgroup (Perm X)) [IsPreprimitive G X] :
    ((∃ x y : X, x ≠ y ∧ swap x y ∈ G) →
      (∀ x y : X, x ≠ y → swap x y ∈ G) ∧ (Finite X → G = ⊤)) ∧
    ((∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ cyc x y z ∈ G) →
      (∀ x y z : X, x ≠ y → x ≠ z → y ≠ z → cyc x y z ∈ G) ∧
      (∀ [Fintype X], alternatingGroup X ≤ G ∧ (G = alternatingGroup X ∨ G = ⊤))) := by
  constructor
  · rintro ⟨x₀, y₀, hne, h₀⟩
    have all := all_swaps hne h₀
    refine ⟨all, fun _ => ?_⟩
    rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨x, y, hxy, rfl⟩
    exact all x y hxy
  · rintro ⟨x₀, y₀, z₀, h1, h2, h3, h₀⟩
    have all := all_cyc h1 h2 h3 h₀
    refine ⟨all, fun {_} => ?_⟩
    have le : alternatingGroup X ≤ G := by
      rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro σ hσ
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (isThreeCycle_iff σ).1 hσ
      exact all x y z hxy hxz hyz
    refine ⟨le, ?_⟩
    -- the index of `G` divides the index `2` of the alternating group
    have hd : G.index ∣ 2 := by
      rw [← alternatingGroup.index_eq_two (α := X)]; exact Subgroup.index_dvd_of_le le
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact Or.inr (Subgroup.index_eq_one.1 h)
    · refine Or.inl (le_antisymm ?_ le)
      have hr := Subgroup.relIndex_mul_index le
      rw [h, alternatingGroup.index_eq_two] at hr
      exact Subgroup.relIndex_eq_one.1 (by omega)

end Arche.Lessons.PermutationGroups.Jordan
