import Arche.Lessons.SimplicialCohomology.Shared

/-! A complex of free modules of finite rank over a principal ideal domain `R`, for example over
`ℤ`, is a direct sum of pieces `R` and `R → R`. Homology and cohomology are read off from the
pieces. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.SmallPieces
open Arche.Lessons.SimplicialCohomology.Shared Module
variable {R : Type} [CommRing R]

/-- Bases of all the groups of a complex for which every basis element belongs to one piece.
The elements `inl j` are cycles. The element `inr i` of degree `n+1` is mapped to `d` times the
cycle with the index `at' i`. So the pieces are `R` in degree `n` for the `j` that are not met,
and `R --d--> R` for each `i`. Over `ℤ` one can change the signs of the `inr i`, so `d ≠ 0` is as
good as `d ≥ 1`. -/
structure Split (D : Cx.{0} R) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  b : ∀ n, Basis (Fin (p n) ⊕ Fin (q n)) R (D.X n)
  bottom : q 0 = 0
  hit : ∀ n, Fin (q (n+1)) → Fin (p n)
  inj : ∀ n, Function.Injective (hit n)
  d : ∀ n, Fin (q n) → R
  pos : ∀ n i, d (n+1) i ≠ 0
  cycle : ∀ n j, D.bd n (b (n+1) (.inl j)) = 0
  pair : ∀ n i, D.bd n (b (n+1) (.inr i)) = d (n+1) i • b n (.inl (hit n i))

/-- Smith's normal form for the boundaries inside the cycles. -/
lemma smith [IsDomain R] [IsPrincipalIdealRing R] (D : Cx.{0} R) [∀ n, Module.Free R (D.X n)]
    [∀ n, Module.Finite R (D.X n)] (n : ℕ) :
    ∃ (p r : ℕ) (z : Basis (Fin p) R (D.Z n)) (w : Basis (Fin r) R (D.B n))
      (f : Fin r → Fin p) (d : Fin r → R), Function.Injective f ∧ (∀ i, d i ≠ 0) ∧
      ∀ i, (w i).val = d i • (z (f i)).val := by
  let N := (D.B n).comap (D.Z n).subtype
  have sub : D.B n ≤ D.Z n := by
    rintro _ ⟨x, rfl⟩
    cases n with
    | zero => trivial
    | succ n => exact D.sq n x
  let e : N ≃ₗ[R] D.B n := Submodule.comapSubtypeEquivOfLe sub
  obtain ⟨_, z⟩ := Submodule.basisOfPid (Module.finBasis R (D.X n)) (D.Z n)
  obtain ⟨r, s⟩ := Submodule.smithNormalForm z N
  refine ⟨_, r, s.bM, s.bN.map e, s.f, s.a, s.f.injective, fun i h => ?_, fun i => ?_⟩
  · apply s.bN.ne_zero i
    apply Subtype.ext
    rw [s.snf i, h, zero_smul]; rfl
  · exact congrArg Subtype.val (s.snf i)

/-- `C_{n+1}` is the sum of the cycles and a complement that is mapped onto the boundaries. -/
lemma complement (D : Cx.{0} R) (n : ℕ) {α β : Type} (z : Basis α R (D.Z (n+1)))
    (w : Basis β R (D.B n)) :
    ∃ b : Basis (α ⊕ β) R (D.X (n+1)), (∀ j, b (.inl j) = (z j).val) ∧
      ∀ i, D.bd n (b (.inr i)) = (w i).val := by
  choose g hg using fun i => (w i).property
  let s : D.B n →ₗ[R] D.X (n+1) := w.constr R g
  have hs : ∀ y : D.B n, D.bd n (s y) = y.val := by
    intro y
    refine LinearMap.congr_fun (f := (D.bd n).comp s) (g := (D.B n).subtype)
      (w.ext fun i => ?_) y
    rw [LinearMap.comp_apply, w.constr_basis, hg]; rfl
  let t : (D.Z (n+1) × D.B n) →ₗ[R] D.X (n+1) := (D.Z (n+1)).subtype.coprod s
  have ht : ∀ x y, t (x, y) = x.val + s y := fun x y => LinearMap.coprod_apply _ _ _
  have hz : ∀ x : D.Z (n+1), D.bd n x.val = 0 := fun x => x.property
  have bij : Function.Bijective t := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x, y⟩ h
      rw [ht] at h
      have k := congrArg (D.bd n) h
      rw [map_add, hz, hs, zero_add, map_zero] at k
      have y0 : y = 0 := Subtype.ext k
      rw [y0, map_zero, add_zero] at h
      rw [y0, show x = 0 from Subtype.ext h]; rfl
    · intro x
      let y : D.B n := ⟨D.bd n x, x, rfl⟩
      have c : x - s y ∈ D.Z (n+1) := by
        change D.bd n (x - s y) = 0
        rw [map_sub, hs, sub_self]
      exact ⟨(⟨_, c⟩, y), by rw [ht]; exact sub_add_cancel _ _⟩
  refine ⟨(z.prod w).map (LinearEquiv.ofBijective t bij), fun j => ?_, fun i => ?_⟩
  · rw [Basis.map_apply, LinearEquiv.ofBijective_apply]
    rw [show (z.prod w) (.inl j) = (z j, 0) from Prod.ext (by simp) (by simp), ht, map_zero,
      add_zero]
  · rw [Basis.map_apply, LinearEquiv.ofBijective_apply]
    rw [show (z.prod w) (.inr i) = (0, w i) from Prod.ext (by simp) (by simp), ht, map_add, hs]
    simp

/-- Step 2 of top.cohomology.universal.proof. The complex is a direct sum of small pieces. -/
theorem split [IsDomain R] [IsPrincipalIdealRing R] (D : Cx.{0} R) [∀ n, Module.Free R (D.X n)] [∀ n, Module.Finite R (D.X n)] :
    Nonempty (Split D) := by
  choose p r z w f d inj pos eq using smith D
  choose b hz hw using fun n => complement D n (z (n+1)) (w n)
  let q : ℕ → ℕ := fun n => Nat.casesOn n 0 r
  let b₀ : Basis (Fin (p 0) ⊕ Fin 0) R (D.X 0) :=
    ((z 0).map (LinearEquiv.ofTop (D.Z 0) rfl)).reindex (Equiv.sumEmpty _ _).symm
  have h₀ : ∀ j, b₀ (.inl j) = (z 0 j).val := fun j => by simp [b₀]; rfl
  let c : ∀ n, Basis (Fin (p n) ⊕ Fin (q n)) R (D.X n) := fun n => match n with
    | 0 => b₀
    | n+1 => b n
  have hc : ∀ n j, c n (.inl j) = (z n j).val := fun n j => match n with
    | 0 => h₀ j
    | n+1 => hz n j
  exact ⟨⟨p, q, c, rfl, f, inj, fun n => match n with | 0 => fun _ => 1 | n+1 => d n, pos,
    fun n j => (congrArg _ (hc (n+1) j)).trans (z (n+1) j).property,
    fun n i => by rw [hc]; exact (hw n i).trans (eq n i)⟩⟩

variable {D : Cx.{0} R} (S : Split D)

/-- The pieces `R` in degree `n`. -/
abbrev Split.Free (n : ℕ) := {j : Fin (S.p n) // ∀ i, S.hit n i ≠ j}
/-- The group of the pieces `R --d--> R` that begin in degree `n`. -/
abbrev Split.Tor (n : ℕ) := ∀ i : Fin (S.q n), R ⧸ Ideal.span {S.d n i}

lemma Split.coord_hit (n : ℕ) (x : D.X (n+1)) (i : Fin (S.q (n+1))) :
    (S.b n).repr (D.bd n x) (.inl (S.hit n i)) = S.d (n+1) i * (S.b (n+1)).repr x (.inr i) := by
  refine LinearMap.congr_fun
    (f := ((S.b n).coord (.inl (S.hit n i))).comp (D.bd n))
    (g := S.d (n+1) i • (S.b (n+1)).coord (.inr i)) ((S.b (n+1)).ext ?_) x
  rintro (j | k)
  · simp [S.cycle]
  · by_cases h : k = i
    · subst h; simp [S.pair]
    · have : S.hit n k ≠ S.hit n i := fun e => h (S.inj n e)
      simp [S.pair, this, h]

lemma Split.coord_free (n : ℕ) (x : D.X (n+1)) (j : S.Free n) :
    (S.b n).repr (D.bd n x) (.inl j.val) = 0 := by
  refine LinearMap.congr_fun
    (f := ((S.b n).coord (.inl j.val)).comp (D.bd n)) (g := 0) ((S.b (n+1)).ext ?_) x
  rintro (k | k)
  · simp [S.cycle]
  · simp [S.pair, j.property k]

lemma Split.coord_rest (n : ℕ) (x : D.X (n+1)) (k : Fin (S.q n)) :
    (S.b n).repr (D.bd n x) (.inr k) = 0 := by
  refine LinearMap.congr_fun
    (f := ((S.b n).coord (.inr k)).comp (D.bd n)) (g := 0) ((S.b (n+1)).ext ?_) x
  rintro (k | k) <;> simp [S.cycle, S.pair]

/-- An element is a cycle if the coordinates of the second kind vanish. -/
lemma Split.mem_Z [IsDomain R] : ∀ (n : ℕ) (x : D.X n), x ∈ D.Z n ↔ ∀ k, (S.b n).repr x (.inr k) = 0
  | 0, _ => ⟨fun _ k => by have := S.bottom; have := k.isLt; omega, fun _ => trivial⟩
  | n+1, x => by
    change D.bd n x = 0 ↔ _
    constructor
    · intro h k
      have := S.coord_hit n x k
      rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (S.pos n k)
    · intro h
      apply (S.b n).repr.injective
      rw [map_zero]
      ext (j | j)
      · by_cases hj : ∃ i, S.hit n i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [S.coord_hit, h, mul_zero]; rfl
        · exact S.coord_free n x ⟨j, fun i e => hj ⟨i, e⟩⟩
      · exact S.coord_rest n x j

/-- Homology is the sum over the pieces. -/
theorem Split.homology [IsDomain R] (n : ℕ) : Nonempty (D.H n ≃ₗ[R] (S.Free n → R) × S.Tor (n+1)) := by
  let g : D.Z n →ₗ[R] (S.Free n → R) × S.Tor (n+1) := LinearMap.comp
    (LinearMap.prod (LinearMap.pi fun j => (S.b n).coord (.inl j.val))
      (LinearMap.pi fun i => (Submodule.mkQ (Ideal.span {S.d (n+1) i})).comp
        ((S.b n).coord (.inl (S.hit n i))))) (D.Z n).subtype
  have onto : Function.Surjective g := by
    rintro ⟨x, y⟩
    choose c hc using fun i => Submodule.mkQ_surjective _ (y i)
    classical
    let v : Fin (S.p n) ⊕ Fin (S.q n) → R := Sum.elim
      (fun j => if h : ∃ i, S.hit n i = j then c h.choose else
        x ⟨j, fun i e => h ⟨i, e⟩⟩) 0
    let z := (S.b n).equivFun.symm v
    have hv : ∀ k, (S.b n).repr z k = v k := fun k => by
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    refine ⟨⟨z, (S.mem_Z n z).mpr fun k => hv _⟩, Prod.ext ?_ ?_⟩
    · funext j
      change (S.b n).repr z _ = _
      rw [hv]
      exact dite_eq_right (fun ⟨i, h⟩ => j.property i h)
    · funext i
      change Submodule.mkQ _ ((S.b n).repr z _) = _
      have h : ∃ k, S.hit n k = S.hit n i := ⟨i, rfl⟩
      refine Eq.trans ?_ (hc i)
      rw [hv, show v (.inl (S.hit n i)) = c h.choose from dite_eq_left h,
        S.inj n h.choose_spec]
  have ker : (D.B n).comap (D.Z n).subtype = LinearMap.ker g := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x, hx⟩
      have hx : D.bd n x = z.val := hx
      refine Prod.ext ?_ ?_
      · funext j
        change (S.b n).repr z.val _ = 0
        rw [← hx]; exact S.coord_free n x j
      · funext i
        refine (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ?_)
        change _ ∣ (S.b n).repr z.val _
        rw [← hx, S.coord_hit]; exact ⟨_, rfl⟩
    · intro h
      have h1 := fun j => congrFun (congrArg Prod.fst h) j
      have h2 := fun i => Ideal.mem_span_singleton.mp <| (Submodule.Quotient.mk_eq_zero _).mp
        (congrFun (congrArg Prod.snd h) i)
      choose c hc using h2
      refine ⟨(S.b (n+1)).equivFun.symm (Sum.elim 0 c), ?_⟩
      have hv : ∀ k, (S.b (n+1)).repr ((S.b (n+1)).equivFun.symm (Sum.elim 0 c)) k =
          (Sum.elim 0 c : _ → R) k := fun k => by
        rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      apply (S.b n).repr.injective
      ext (j | j)
      · by_cases hj : ∃ i, S.hit n i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [S.coord_hit, hv]; exact (hc i).symm
        · exact (S.coord_free n _ ⟨j, fun i e => hj ⟨i, e⟩⟩).trans
            (h1 ⟨j, fun i e => hj ⟨i, e⟩⟩).symm
      · exact (S.coord_rest n _ j).trans (((S.mem_Z n _).mp z.property) j).symm
  exact ⟨((Submodule.quotEquivOfEq _ _ ker).trans
    (g.quotKerEquivOfSurjective onto))⟩

/-- A cochain is a cocycle if it vanishes on the ends of the pieces with two terms. -/
lemma Split.mem_ZC [IsDomain R] (n : ℕ) (f : D.Co n) :
    f ∈ D.ZC n ↔ ∀ i, f (S.b n (.inl (S.hit n i))) = 0 := by
  rw [Cx.mem_ZC]
  constructor
  · intro h i
    have := h (S.b (n+1) (.inr i))
    rw [S.pair, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (S.pos n i)
  · intro h x
    refine LinearMap.congr_fun (f := f.comp (D.bd n)) (g := 0) ((S.b (n+1)).ext ?_) x
    rintro (j | i)
    · simp [S.cycle]
    · simp [S.pair, h]

/-- A cochain is a coboundary if it vanishes on the cycles and is divisible by `d` on the
beginnings of the pieces. The dual of the multiplication by `d` is the multiplication by `d`. -/
lemma Split.mem_BC : ∀ (n : ℕ) (f : D.Co n), f ∈ D.BC n ↔
    (∀ j, f (S.b n (.inl j)) = 0) ∧ ∀ i, S.d n i ∣ f (S.b n (.inr i))
  | 0, f => by
    have none : Fin (S.q 0) → False := fun k => by
      have := S.bottom; have := k.isLt; omega
    change f = 0 ↔ _
    constructor
    · rintro rfl; exact ⟨fun _ => rfl, fun k => (none k).elim⟩
    · rintro ⟨h, _⟩
      refine (S.b 0).ext ?_
      rintro (j | j)
      · exact h j
      · exact (none j).elim
  | n+1, f => by
    rw [Cx.mem_BC]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨fun j => ?_, fun i => ?_⟩
      · rw [Cx.δ_apply, S.cycle, map_zero]
      · rw [Cx.δ_apply, S.pair, map_smul]; exact ⟨_, rfl⟩
    · rintro ⟨h, k⟩
      choose c hc using k
      classical
      let v : Fin (S.p n) ⊕ Fin (S.q n) → R := Sum.elim
        (fun j => if h : ∃ i, S.hit n i = j then c h.choose else 0) 0
      refine ⟨(S.b n).constr R v, (S.b (n+1)).ext ?_⟩
      rintro (j | i)
      · rw [Cx.δ_apply, S.cycle, map_zero, h]
      · have e : ∃ k, S.hit n k = S.hit n i := ⟨i, rfl⟩
        rw [Cx.δ_apply, S.pair, map_smul, Basis.constr_basis, hc,
          show v (.inl (S.hit n i)) = c e.choose from dite_eq_left e, S.inj n e.choose_spec]
        rfl

/-- Cohomology is the sum over the pieces, and those with two terms count one degree higher. -/
theorem Split.cohomology [IsDomain R] (n : ℕ) : Nonempty (D.HC n ≃ₗ[R] (S.Free n → R) × S.Tor n) := by
  let g : D.ZC n →ₗ[R] (S.Free n → R) × S.Tor n := LinearMap.comp
    (LinearMap.prod (LinearMap.pi fun j => LinearMap.applyₗ (S.b n (.inl j.val)))
      (LinearMap.pi fun i => (Submodule.mkQ (Ideal.span {S.d n i})).comp
        (LinearMap.applyₗ (S.b n (.inr i))))) (D.ZC n).subtype
  have onto : Function.Surjective g := by
    rintro ⟨x, y⟩
    choose c hc using fun i => Submodule.mkQ_surjective _ (y i)
    classical
    let v : Fin (S.p n) ⊕ Fin (S.q n) → R := Sum.elim
      (fun j => if h : ∃ i, S.hit n i = j then 0 else x ⟨j, fun i e => h ⟨i, e⟩⟩) c
    have hv : ∀ k, (S.b n).constr R v (S.b n k) = v k := (S.b n).constr_basis ℤ v
    refine ⟨⟨(S.b n).constr R v, (S.mem_ZC n _).mpr fun i => ?_⟩, Prod.ext ?_ ?_⟩
    · rw [hv]; exact dite_eq_left ⟨i, rfl⟩
    · funext j
      change (S.b n).constr R v _ = _
      rw [hv]
      exact dite_eq_right (fun ⟨i, h⟩ => j.property i h)
    · funext i
      change Submodule.mkQ _ ((S.b n).constr R v _) = _
      rw [hv]; exact hc i
  have ker : (D.BC n).comap (D.ZC n).subtype = LinearMap.ker g := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_comap, S.mem_BC]
    constructor
    · rintro ⟨h, k⟩
      exact Prod.ext (funext fun j => h j)
        (funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr (k i)))
    · intro h
      refine ⟨fun j => ?_, fun i => Ideal.mem_span_singleton.mp <| (Submodule.Quotient.mk_eq_zero _).mp
        (congrFun (congrArg Prod.snd h) i)⟩
      by_cases hj : ∃ i, S.hit n i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (S.mem_ZC n _).mp f.property i
      · exact congrFun (congrArg Prod.fst h) ⟨j, fun i e => hj ⟨i, e⟩⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ ker).trans
    (g.quotKerEquivOfSurjective onto))⟩

end Arche.Lessons.SimplicialCohomology.SmallPieces
