import Arche.Lessons.Next.N4Sheets.SharedC
import Arche.Lessons.Next.N2Sums.CountLattices

/-!
`top.sheets.torus-coverings`: the torus is the plane modulo `ℤ²`, and its path connected coverings with
`n` sheets are the plane modulo the subgroups of index `n`. All spaces above are tori.
-/

namespace Arche.Lessons.Next.N4Sheets.TorusCoverings
open Set Topology SharedC Arche.Lessons.Coverings
open Arche.Lessons.Next.N2Sums

noncomputable section

universe u

abbrev T := Circle × Circle
abbrev Plane := ℝ × ℝ
/-- The group `ℤ²`, written multiplicatively. -/
abbrev L := Multiplicative (Fin 2 → ℤ)

/-- `ℤ²` acts on the plane by translations. -/
instance act : MulAction L Plane where
  smul g x := (x.1 + g.toAdd 0, x.2 + g.toAdd 1)
  one_smul x := by
    change (x.1 + ((0 : ℤ) : ℝ), x.2 + ((0 : ℤ) : ℝ)) = x
    simp
  mul_smul g k x := by
    change (x.1 + ((g.toAdd 0 + k.toAdd 0 : ℤ) : ℝ), x.2 + ((g.toAdd 1 + k.toAdd 1 : ℤ) : ℝ)) =
      (x.1 + k.toAdd 0 + g.toAdd 0, x.2 + k.toAdd 1 + g.toAdd 1)
    push_cast
    ext <;> ring

lemma smul_def (g : L) (x : Plane) : g • x = (x.1 + g.toAdd 0, x.2 + g.toAdd 1) := rfl

/-- `t ↦ e^{2πit}`. -/
def e (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

lemma e_eq {s t : ℝ} : e s = e t ↔ ∃ m : ℤ, s = t + m := by
  have pi := Real.two_pi_pos.ne'
  refine Circle.exp_eq_exp.trans (exists_congr fun m => ?_)
  rw [show 2 * Real.pi * t + m * (2 * Real.pi) = 2 * Real.pi * (t + m) by ring]
  exact mul_right_inj' pi

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  rw [e, mul_add, Circle.exp_add]; rfl

lemma e_zsmul (n : ℤ) (t : ℝ) : e (n * t) = e t ^ n := by
  rw [e, e, ← Circle.exp_zsmul]
  congr 1
  simp; ring

lemma e_cont : Continuous e := by unfold e; fun_prop
lemma e_open : IsOpenMap e :=
  Circle.isCoveringMap_exp.isOpenMap.comp (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap
lemma e_onto : Function.Surjective e := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * Real.pi), by rw [e, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

/-- The identification of `T` with `ℝ²/ℤ²`. -/
def q (x : Plane) : T := (e x.1, e x.2)

lemma q_quot : IsQuotientMap q :=
  ((e_open.prodMap e_open).isQuotientMap (e_cont.prodMap e_cont) (e_onto.prodMap e_onto))

lemma q_eq {x y : Plane} : q x = q y ↔ ∃ g : L, g • y = x := by
  rw [q, q, Prod.ext_iff]
  simp only [e_eq]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨.ofAdd ![m, n], Prod.ext hm.symm hn.symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩

lemma one_le_abs {m : ℤ} (h : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

/-- Step 2, the first half: small discs are moved off themselves. -/
lemma hq : IsQuotientCoveringMap q L := by
  refine moved q_quot ⟨fun g => by simp only [smul_def]; fun_prop⟩ q_eq fun g hg x => ?_
  have : g.toAdd 0 ≠ 0 ∨ g.toAdd 1 ≠ 0 := by
    by_contra! h
    refine hg (Multiplicative.toAdd.injective ?_)
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [smul_def, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]
  exact le_max_iff.mpr (this.imp one_le_abs one_le_abs)

instance : LocallyPathConnectedSpace T := q_quot.locallyPathConnectedSpace

/-! ### The torus above -/

/-- The linear map of the plane with the matrix `A`. -/
def lin (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Plane) : Plane :=
  (A 0 0 * x.1 + A 0 1 * x.2, A 1 0 * x.1 + A 1 1 * x.2)

/-- The map of the torus to itself that it induces. -/
def wrap (A : Matrix (Fin 2) (Fin 2) ℤ) (z : T) : T :=
  (z.1 ^ A 0 0 * z.2 ^ A 0 1, z.1 ^ A 1 0 * z.2 ^ A 1 1)

/-- The subgroup `Aℤ²`. -/
def lat (A : Matrix (Fin 2) (Fin 2) ℤ) : Subgroup L :=
  AddSubgroup.toSubgroup A.mulVecLin.range.toAddSubgroup

lemma mem_lat {A : Matrix (Fin 2) (Fin 2) ℤ} {g : L} :
    g ∈ lat A ↔ ∃ m n : ℤ, A 0 0 * m + A 0 1 * n = g.toAdd 0 ∧ A 1 0 * m + A 1 1 * n = g.toAdd 1 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k 0, k 1, ?_, ?_⟩ <;> refine Eq.trans ?_ (congrFun hk _) <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨m, n, h0, h1⟩
    refine ⟨![m, n], ?_⟩
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

lemma wrap_q (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Plane) : wrap A (q x) = q (lin A x) := by
  simp only [wrap, q, lin, e_add, e_zsmul]

/-- An invertible linear map is a homeomorphism of the plane. -/
lemma lin_quot {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    IsQuotientMap (lin A) ∧ Function.Injective (lin A) := by
  have d : (A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) ≠ 0 := by
    rw [Matrix.det_fin_two] at hA; exact_mod_cast hA
  let F : Plane ≃ₜ Plane :=
    { toFun := lin A
      invFun := fun y => ((A 1 1 * y.1 - A 0 1 * y.2) / (A 0 0 * A 1 1 - A 0 1 * A 1 0),
        (A 0 0 * y.2 - A 1 0 * y.1) / (A 0 0 * A 1 1 - A 0 1 * A 1 0))
      left_inv := fun x => by
        unfold lin; ext <;> dsimp only <;> rw [div_eq_iff d] <;> ring
      right_inv := fun x => by
        unfold lin; ext <;> dsimp only <;>
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff d] <;> ring
      continuous_toFun := by unfold lin; fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨F.isQuotientMap, F.injective⟩

/-- Step 2, the second half: the linear map carries `ℤ²` onto `Λ = Aℤ²`, and so it induces a
homeomorphism from `ℝ²/ℤ²` to `ℝ²/Λ`. Over the torus this is `wrap A`. -/
theorem model {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    Iso (wrap A) (down hq (lat A)) := by
  obtain ⟨lq, li⟩ := lin_quot hA
  have pq : IsQuotientMap (Quotient.mk (MulAction.orbitRel (lat A) Plane)) := isQuotientMap_quotient_mk'
  obtain ⟨F, hF⟩ := glue q_quot (pq.comp lq) fun x y => by
    refine q_eq.trans (Iff.trans ?_ (mk_eq (lat A) _ _).symm)
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨.ofAdd ![A 0 0 * g.toAdd 0 + A 0 1 * g.toAdd 1, A 1 0 * g.toAdd 0 + A 1 1 * g.toAdd 1],
        mem_lat.mpr ⟨_, _, rfl, rfl⟩, ?_⟩
      ext <;> simp [smul_def, lin] <;> ring
    · rintro ⟨g, hg, eq⟩
      obtain ⟨m, n, h0, h1⟩ := mem_lat.mp hg
      refine ⟨.ofAdd ![m, n], li (Eq.trans ?_ eq)⟩
      rw [smul_def g, ← h0, ← h1]
      ext <;> simp [smul_def, lin] <;> ring
  refine ⟨F, funext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := q_quot.surjective z
  rw [Function.comp_apply, hF, wrap_q]
  rfl

/-- A subgroup of finite index has a basis with two elements, and these are linearly independent. -/
theorem basis (Λ : Subgroup L) (h : Λ.index ≠ 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det ≠ 0 ∧ lat A = Λ := by
  let N : AddSubgroup (Fin 2 → ℤ) := Subgroup.toAddSubgroup' Λ
  have hN : N.index ≠ 0 := h
  -- at most two, by `grp.abelian.subgroups-of-free-abelian`
  obtain ⟨m, hm, b⟩ : ∃ m ≤ 2, Nonempty (Module.Basis (Fin m) ℤ (AddSubgroup.toIntSubmodule N)) := by
    obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 2)) (AddSubgroup.toIntSubmodule N)
    refine ⟨m, ?_, ⟨b⟩⟩
    have := (AddSubgroup.toIntSubmodule N).finrank_le
    rwa [Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin] at this
  obtain ⟨b⟩ := b
  let v (j : Fin 2) : Fin 2 → ℤ := if h : j.val < m then b ⟨j, h⟩ else 0
  have hv (j) : v j ∈ N := by
    unfold v; split
    · exact (b _).2
    · exact N.zero_mem
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => v j i
  have mv (k : Fin 2 → ℤ) (i) : A.mulVec k i = ∑ j, v j i * k j := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
  have gen {x} (hx : x ∈ N) : ∃ k, A.mulVec k = x := by
    refine ⟨fun j => if h : j.val < m then b.repr ⟨x, hx⟩ ⟨j, h⟩ else 0, ?_⟩
    have s := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    refine Eq.trans ?_ s
    have pad (F : Fin m → ℤ) :
        ∑ j : Fin 2, (if h : j.val < m then F ⟨j, h⟩ else 0) = ∑ j, F j := by
      interval_cases m <;> simp [Fin.sum_univ_two]
    ext i
    rw [Submodule.coe_sum, Finset.sum_apply, mv]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (pad fun j => b.repr ⟨x, hx⟩ j * (b j).1 i)
    unfold v
    split
    · exact mul_comm _ _
    · exact mul_zero _
  -- if all elements were on one line, no multiple of a unit vector outside it would be in `Λ`
  have full : ∀ i, ∃ k, A.mulVec k = Pi.single i (N.index : ℤ) := fun i => by
    have := N.nsmul_index_mem (Pi.single i 1)
    refine (gen this).imp fun k hk => hk.trans ?_
    rw [← Pi.single_smul]
    simp
  choose C hC using full
  have prod : A * Matrix.of (fun i j => C j i) = Matrix.diagonal fun _ => (N.index : ℤ) := by
    ext i j
    refine (congrFun (hC j) i).trans ?_
    simp [Matrix.diagonal_apply, Pi.single_apply]
  refine ⟨A, fun d => ?_, ?_⟩
  · have := congrArg Matrix.det prod
    rw [Matrix.det_mul, d, zero_mul, Matrix.det_diagonal] at this
    simp at this
    exact hN (pow_eq_zero_iff two_ne_zero |>.mp (by exact_mod_cast this.symm))
  · ext g
    constructor
    · rintro ⟨k, hk⟩
      change A.mulVec k = g.toAdd at hk
      change g.toAdd ∈ N
      have : A.mulVec k = ∑ j, k j • v j := by
        ext i
        simp [Matrix.mulVec, dotProduct, A, mul_comm]
      rw [← hk, this]
      exact N.sum_mem fun j _ => N.zsmul_mem (hv j) _
    · intro hg
      exact gen hg

/-- Step 1: there are `σ(n)` subgroups of index `n`. -/
theorem number {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Fin (∑ d ∈ n.divisors, d) ≃ {Λ : Subgroup L // Λ.index = n}) := by
  have fin := CountLattices.countLattices.1 2 n hn
  have two := CountLattices.countLattices.2.2.2.2.2.1 n hn
  rw [← two, CountLattices.a]
  exact ⟨(Finite.equivFin _).symm.trans
    (AddSubgroup.toSubgroup.toEquiv.subtypeEquiv fun H => by
      change H.index = n ↔ (AddSubgroup.toSubgroup H).index = n
      rw [AddSubgroup.index_toSubgroup])⟩

/-- The covering `ℝ²/Λ` with its number of sheets, in the form of a map of the torus to itself. -/
theorem wrapped {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    Sheeted (wrap A) (lat A).index :=
  (sheeted hq _).of_iso (model hA)

/-- Coverings of the form `wrap A` are isomorphic exactly if the subgroups are equal. -/
theorem wrap_same {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Iso (wrap A) (wrap B) ↔ lat A = lat B := by
  rw [← same hq]
  exact ⟨fun h => ((model hA).symm.trans h).trans (model hB),
    fun h => ((model hA).trans h).trans (model hB).symm⟩

/-! ### Two sheets -/

/-- The subgroup of the `v` for which the homomorphism `f` is even has the index `2`. -/
lemma even_index {A : Matrix (Fin 2) (Fin 2) ℤ} (f : (Fin 2 → ℤ) →+ ℤ) (v : Fin 2 → ℤ)
    (hv : f v = 1) (h : ∀ g : L, g ∈ lat A ↔ Even (f g.toAdd)) : (lat A).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨.ofAdd v, fun g => ?_⟩
  rw [h, h, toAdd_mul, map_add, toAdd_ofAdd, hv]
  rcases Int.even_or_odd (f g.toAdd) with e | o
  · exact Or.inr ⟨e, by simpa [Int.not_even_iff_odd] using e.add_one⟩
  · exact Or.inl ⟨o.add_one, by simpa [Int.not_even_iff_odd] using o⟩

abbrev A₁ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]
abbrev A₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 2]
abbrev A₃ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

lemma lat₁ (g : L) : g ∈ lat A₁ ↔ Even (g.toAdd 0) := by
  rw [mem_lat]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨fun ⟨m, n, h, _⟩ => ⟨m, by omega⟩, fun ⟨m, h⟩ => ⟨m, g.toAdd 1, by omega, by omega⟩⟩
lemma lat₂ (g : L) : g ∈ lat A₂ ↔ Even (g.toAdd 1) := by
  rw [mem_lat]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨fun ⟨m, n, _, h⟩ => ⟨n, by omega⟩, fun ⟨m, h⟩ => ⟨g.toAdd 0, m, by omega, by omega⟩⟩
lemma lat₃ (g : L) : g ∈ lat A₃ ↔ Even (g.toAdd 0 + g.toAdd 1) := by
  rw [mem_lat]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨fun ⟨m, n, h, h'⟩ => ⟨m, by omega⟩,
    fun ⟨m, h⟩ => ⟨m, g.toAdd 0 - m, by omega, by omega⟩⟩

/-- Certifies `top.sheets.torus-coverings.proof`, parts (a) and (b). -/
theorem torusCoverings :
    -- (a) `σ(n)` coverings, no two isomorphic, and these are all; the space above is a torus
    (∀ n : ℕ, 1 ≤ n → ∃ c : Fin (∑ d ∈ n.divisors, d) → T → T,
      (∀ i, Sheeted (c i) n) ∧ (∀ i j, Iso (c i) (c j) → i = j) ∧
      ∀ (D : Type u) [TopologicalSpace D] (r : D → T), Sheeted r n →
        (∃ i, Iso r (c i)) ∧ Nonempty (D ≃ₜ T)) ∧
    -- (b)
    (let c : Fin 3 → T → T :=
      ![fun z => (z.1 ^ 2, z.2), fun z => (z.1, z.2 ^ 2), fun z => (z.1 * z.2, z.1 * z.2⁻¹)]
     (∀ i, Sheeted (c i) 2) ∧ (∀ i j, Iso (c i) (c j) → i = j) ∧
      ∀ (D : Type u) [TopologicalSpace D] (r : D → T), Sheeted r 2 → ∃ i, Iso r (c i)) := by
  have a : ∀ n : ℕ, 1 ≤ n → ∃ c : Fin (∑ d ∈ n.divisors, d) → T → T,
      (∀ i, Sheeted (c i) n) ∧ (∀ i j, Iso (c i) (c j) → i = j) ∧
      ∀ (D : Type u) [TopologicalSpace D] (r : D → T), Sheeted r n →
        (∃ i, Iso r (c i)) ∧ Nonempty (D ≃ₜ T) := by
    intro n hn
    obtain ⟨s⟩ := number hn
    choose A hA hl using fun i => basis (s i).1 (by rw [(s i).2]; omega)
    refine ⟨fun i => wrap (A i), fun i => ?_, fun i j h => ?_, fun D _ r hr => ?_⟩
    · have := wrapped (hA i)
      rwa [hl, (s i).2] at this
    · rw [wrap_same (hA i) (hA j), hl, hl] at h
      exact s.injective (Subtype.ext h)
    · obtain ⟨Λ, hΛ, iso⟩ := every hq (by omega) hr
      have : Iso r (wrap (A (s.symm ⟨Λ, hΛ⟩))) := by
        refine iso.trans (Iso.symm ?_)
        have := model (hA (s.symm ⟨Λ, hΛ⟩))
        rwa [hl, s.apply_symm_apply] at this
      exact ⟨⟨_, this⟩, ⟨this.choose⟩⟩
  refine ⟨a, ?_⟩
  -- Step 3
  intro c
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![A₁, A₂, A₃]
  have hB (i) : (B i).det ≠ 0 := by
    fin_cases i <;> simp [B, Matrix.det_fin_two]
  have hc (i) : c i = wrap (B i) := by
    fin_cases i <;> funext z <;> simp [c, B, wrap]
  have two (i) : (lat (B i)).index = 2 := by
    fin_cases i
    · exact even_index (Pi.evalAddMonoidHom _ 0) ![1, 0] rfl lat₁
    · exact even_index (Pi.evalAddMonoidHom _ 1) ![0, 1] rfl lat₂
    · exact even_index (Pi.evalAddMonoidHom (fun _ => ℤ) 0 + Pi.evalAddMonoidHom (fun _ => ℤ) 1) ![1, 0] rfl
        fun g => (lat₃ g).trans (by rw [AddMonoidHom.add_apply]; rfl)
  have sh (i) : Sheeted (c i) 2 := by
    rw [hc, ← two i]; exact wrapped (hB i)
  have inj (i j) (h : Iso (c i) (c j)) : i = j := by
    rw [hc, hc, wrap_same (hB i) (hB j)] at h
    have p := SetLike.ext_iff.mp h (.ofAdd ![1, 0])
    have p' := SetLike.ext_iff.mp h (.ofAdd ![0, 1])
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert p p'; simp [B, lat₁, lat₂, lat₃])
  refine ⟨sh, inj, fun D _ r hr => ?_⟩
  -- `σ(2) = 3`, so these are all
  obtain ⟨s⟩ := number (n := 2) (by norm_num)
  let f (i : Fin 3) : {Λ : Subgroup L // Λ.index = 2} := ⟨lat (B i), two i⟩
  have fi : Function.Injective f := fun i j h => inj i j (by
    rw [hc, hc, wrap_same (hB i) (hB j)]
    exact congrArg Subtype.val h)
  have three : ∑ d ∈ Nat.divisors 2, d = 3 := by decide
  have fs : Function.Surjective fun i => s.symm (f i) :=
    ((s.symm.injective.comp fi).bijective_of_nat_card_le (by simp [three])).2
  obtain ⟨Λ, hΛ, iso⟩ := every hq two_ne_zero hr
  obtain ⟨i, hi⟩ := fs (s.symm ⟨Λ, hΛ⟩)
  obtain rfl : lat (B i) = Λ := congrArg Subtype.val (s.symm.injective hi)
  exact ⟨i, hc i ▸ iso.trans (model (hB i)).symm⟩

end

end Arche.Lessons.Next.N4Sheets.TorusCoverings
