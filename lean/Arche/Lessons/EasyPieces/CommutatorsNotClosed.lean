import Mathlib

/-! Certificate of `x.grp.solvable.derived-subgroup.06.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.CommutatorsNotClosed

open scoped commutatorElement CharTwo

/-! ## Counterexample: a group in which a product of two commutators is not a commutator -/

private abbrev V4 := Fin 4 → ZMod 2

private lemma add_self_V4 (v : V4) : v + v = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (v i)

private def cocycle (v w : V4) : V4 :=
  ![v 0 * w 3, v 1 * w 2, v 1 * w 3, v 2 * w 3]

private lemma cocycle_zero_left (w : V4) : cocycle 0 w = 0 := by
  ext i; fin_cases i <;> simp [cocycle]

private lemma cocycle_zero_right (v : V4) : cocycle v 0 = 0 := by
  ext i; fin_cases i <;> simp [cocycle]

private lemma cocycle_add_left (v₁ v₂ w : V4) :
    cocycle (v₁ + v₂) w = cocycle v₁ w + cocycle v₂ w := by
  ext i; fin_cases i <;> simp [cocycle, add_mul]

private lemma cocycle_add_right (v w₁ w₂ : V4) :
    cocycle v (w₁ + w₂) = cocycle v w₁ + cocycle v w₂ := by
  ext i; fin_cases i <;> simp [cocycle, mul_add]

private structure G256 where
  v : V4
  w : V4

private instance : Mul G256 where
  mul x y := ⟨x.v + y.v, x.w + y.w + cocycle x.v y.v⟩

private instance : One G256 where
  one := ⟨0, 0⟩

private instance : Inv G256 where
  inv x := ⟨x.v, x.w + cocycle x.v x.v⟩

@[simp] private lemma mul_v (x y : G256) : (x * y).v = x.v + y.v := rfl
@[simp] private lemma mul_w (x y : G256) :
    (x * y).w = x.w + y.w + cocycle x.v y.v := rfl
@[simp] private lemma one_v : (1 : G256).v = 0 := rfl
@[simp] private lemma one_w : (1 : G256).w = 0 := rfl
@[simp] private lemma inv_v (x : G256) : x⁻¹.v = x.v := rfl
@[simp] private lemma inv_w (x : G256) : x⁻¹.w = x.w + cocycle x.v x.v := rfl

private lemma G256_ext {x y : G256} (hv : x.v = y.v) (hw : x.w = y.w) : x = y := by
  cases x; cases y; simp_all

private instance : Group G256 :=
  Group.ofLeftAxioms
    (by
      rintro ⟨v1, w1⟩ ⟨v2, w2⟩ ⟨v3, w3⟩
      apply G256_ext
      · simp only [mul_v]
        abel
      · simp only [mul_w, mul_v, cocycle_add_left, cocycle_add_right]
        abel)
    (by
      rintro ⟨v, w⟩
      apply G256_ext
      · simp only [mul_v, one_v]
        simp
      · simp only [mul_w, one_v, one_w, cocycle_zero_left]
        simp)
    (by
      rintro ⟨v, w⟩
      apply G256_ext
      · simp only [mul_v, inv_v, one_v]
        exact add_self_V4 v
      · simp only [mul_w, inv_v, inv_w, one_w]
        rw [show (w + cocycle v v) + w + cocycle v v =
            (w + w) + (cocycle v v + cocycle v v) by abel]
        simp)

private lemma commutator_G256 (x y : G256) :
    ⁅x, y⁆ = ⟨0, cocycle x.v y.v + cocycle y.v x.v⟩ := by
  rw [commutatorElement_def]
  apply G256_ext
  · simp only [mul_v, inv_v]
    rw [show ((x.v + y.v) + x.v) + y.v =
        (x.v + x.v) + (y.v + y.v) by abel]
    simp [add_self_V4]
  · simp only [mul_w, mul_v, inv_v, inv_w, cocycle_add_left, cocycle_add_right]
    abel_nf
    simp [add_self_V4]

private def b01 (v u : V4) : ZMod 2 := v 0 * u 1 + v 1 * u 0
private def b02 (v u : V4) : ZMod 2 := v 0 * u 2 + v 2 * u 0
private def b03 (v u : V4) : ZMod 2 := v 0 * u 3 + v 3 * u 0
private def b12 (v u : V4) : ZMod 2 := v 1 * u 2 + v 2 * u 1
private def b13 (v u : V4) : ZMod 2 := v 1 * u 3 + v 3 * u 1
private def b23 (v u : V4) : ZMod 2 := v 2 * u 3 + v 3 * u 2

private lemma pfaffian (v u : V4) :
    b01 v u * b23 v u + b02 v u * b13 v u + b03 v u * b12 v u = 0 := by
  simp only [b01, b02, b03, b12, b13, b23]
  ring_nf
  simp

private lemma beta_eq (v u : V4) :
    cocycle v u + cocycle u v = ![b03 v u, b12 v u, b13 v u, b23 v u] := by
  ext i; fin_cases i <;> simp [cocycle, b03, b12, b13, b23, mul_comm]

private lemma beta_ne_missing (v u : V4) :
    cocycle v u + cocycle u v ≠ ![1, 1, 0, 0] := by
  intro h
  have hb : ![b03 v u, b12 v u, b13 v u, b23 v u] = ![1, 1, 0, 0] :=
    (beta_eq v u).symm.trans h
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  have h2 := congrFun hb 2
  have h3 := congrFun hb 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  have hp := pfaffian v u
  rw [h0, h1, h2, h3] at hp
  simp at hp

private theorem exists_counterexample :
    ∃ (G : Type) (_ : Group G) (x y : G),
      x ∈ commutatorSet G ∧ y ∈ commutatorSet G ∧ x * y ∉ commutatorSet G := by
  let e0 : V4 := ![1, 0, 0, 0]
  let e1 : V4 := ![0, 1, 0, 0]
  let e2 : V4 := ![0, 0, 1, 0]
  let e3 : V4 := ![0, 0, 0, 1]
  let X : G256 := ⟨e0, 0⟩
  let Y : G256 := ⟨e3, 0⟩
  let P : G256 := ⟨e1, 0⟩
  let Q : G256 := ⟨e2, 0⟩
  let c1 : G256 := ⁅X, Y⁆
  let c2 : G256 := ⁅P, Q⁆
  refine ⟨G256, inferInstance, c1, c2, ?_⟩
  refine ⟨⟨X, Y, rfl⟩, ⟨P, Q, rfl⟩, ?_⟩
  · have hc1 : c1 = ⟨0, ![1, 0, 0, 0]⟩ := by
      apply G256_ext
      · simp only [c1, commutator_G256, X, Y, e0, e3, cocycle]
      · simp only [c1, commutator_G256, X, Y, e0, e3, cocycle]
        ext i; fin_cases i <;> simp
    have hc2 : c2 = ⟨0, ![0, 1, 0, 0]⟩ := by
      apply G256_ext
      · simp only [c2, commutator_G256, P, Q, e1, e2, cocycle]
      · simp only [c2, commutator_G256, P, Q, e1, e2, cocycle]
        ext i; fin_cases i <;> simp
    have hprod : c1 * c2 = ⟨0, ![1, 1, 0, 0]⟩ := by
      rw [hc1, hc2]
      apply G256_ext
      · simp only [mul_v]
        ext i; fin_cases i <;> simp
      · simp only [mul_w, cocycle]
        ext i; fin_cases i <;> simp
    rw [hprod]
    rintro ⟨a, b, hab⟩
    have hb := congrArg G256.w hab
    simp only [commutator_G256] at hb
    exact beta_ne_missing a.v b.v hb

/-! ## The symmetric group on three letters -/

private def s12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s13 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def c123 : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
private def c132 : Equiv.Perm (Fin 3) := ([0, 2, 1] : List (Fin 3)).formPerm

private lemma s12_sq : s12 * s12 = 1 := by
  ext i; fin_cases i <;> simp [s12]

private lemma s13_sq : s13 * s13 = 1 := by
  ext i; fin_cases i <;> simp [s13]

private lemma s12_inv : s12⁻¹ = s12 := by
  ext i; fin_cases i <;> simp [s12]

private lemma s13_inv : s13⁻¹ = s13 := by
  ext i; fin_cases i <;> simp [s13]

private lemma comm_s12_s13 : ⁅s12, s13⁆ = c123 := by
  rw [commutatorElement_def, s12_inv, s13_inv]
  ext i; fin_cases i <;> simp [s12, s13, c123, Equiv.swap_apply_def]

private lemma c123_sq : c123 ^ 2 = c132 := by
  rw [pow_two]
  ext i; fin_cases i <;> simp [c123, c132, Equiv.swap_apply_def]

private lemma c132_ne_one : c132 ≠ 1 := by
  intro h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  simp [c132, Equiv.swap_apply_def] at h0

private lemma step4_expr_eq_one :
    s12 * s12 * s13 * s13 * s12⁻¹ * s12⁻¹ * s13⁻¹ * s13⁻¹ = 1 := by
  rw [s12_inv, s13_inv]
  simp only [s12_sq, one_mul, s13_sq]

private lemma commprod_eq :
    ⁅s12, s13⁆ * ⁅s12, s13⁆ = c123 ^ 2 := by
  rw [comm_s12_s13, pow_two]

private lemma step4_expr_ne_commprod :
    s12 * s12 * s13 * s13 * s12⁻¹ * s12⁻¹ * s13⁻¹ * s13⁻¹ ≠
      ⁅s12, s13⁆ * ⁅s12, s13⁆ := by
  rw [step4_expr_eq_one, commprod_eq, c123_sq]
  exact c132_ne_one.symm

private lemma commprod_ne :
    ⁅s12, s13⁆ * ⁅s12, s13⁆ ≠ ⁅s12 * s12, s13 * s13⁆ := by
  rw [commprod_eq, c123_sq, s12_sq, s13_sq]
  have h : ⁅(1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))⁆ = 1 := by
    rw [commutatorElement_def]; simp
  rw [h]
  exact c132_ne_one

private lemma s13_mul_s12_ne : s13 * s12 ≠ s12 * s13 := by
  intro h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  simp [s12, s13, Equiv.swap_apply_def] at h0

/-! ## Main statement -/

theorem main :
    -- (1) the identity is a commutator and belongs to the commutator set
    (∀ {G : Type*} [Group G], ⁅(1 : G), (1 : G)⁆ = 1) ∧
    (∀ {G : Type*} [Group G], (1 : G) ∈ commutatorSet G) ∧
    (∀ {G : Type*} [Group G], commutatorSet G = {g | ∃ a b : G, ⁅a, b⁆ = g}) ∧
    -- (2) inverse of a commutator is the reversed commutator
    (∀ {G : Type*} [Group G] (a b : G),
      ⁅a, b⁆⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ ∧
      (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ ∧
      b * a * b⁻¹ * a⁻¹ = ⁅b, a⁆) ∧
    (∀ {G : Type*} [Group G] {x : G}, x ∈ commutatorSet G → x⁻¹ ∈ commutatorSet G) ∧
    -- (3) product of commutators in terms of the eight factors
    (∀ {G : Type*} [Group G] (a b c d : G),
      ⁅a, b⁆ * ⁅c, d⁆ = a * b * a⁻¹ * b⁻¹ * c * d * c⁻¹ * d⁻¹) ∧
    -- inverse of a product is the reversed product of inverses
    (∀ {G : Type*} [Group G] (x y : G), (x * y)⁻¹ = y⁻¹ * x⁻¹) ∧
    -- (5) the computations in step (5)
    (∀ {G : Type*} [Group G] (a b c d : G),
      (a * c)⁻¹ = c⁻¹ * a⁻¹ ∧
      (b * d)⁻¹ = d⁻¹ * b⁻¹ ∧
      (a * c) * (b * d) * (a * c)⁻¹ * (b * d)⁻¹ = ⁅a * c, b * d⁆ ∧
      a * c * b * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ =
        (a * c) * (b * d) * (a * c)⁻¹ * (b * d)⁻¹) ∧
    -- (6) subgroup test: a subset is a subgroup carrier iff it contains 1,
    -- and is closed under inverses and products
    (∀ {G : Type*} [Group G] (S : Set G),
      (∃ H : Subgroup G, (H : Set G) = S) ↔
        ((1 : G) ∈ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S))) ∧
    -- step (4) is false in general
    (¬ ∀ {G : Type*} [Group G] (a b c d : G),
      a * b * a⁻¹ * b⁻¹ * c * d * c⁻¹ * d⁻¹ =
        a * c * b * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹) ∧
    -- the failure in S_3 with a = c = (1 2), b = d = (1 3)
    (⁅s12, s13⁆ = c123 ∧
     ⁅s12, s13⁆ * ⁅s12, s13⁆ = c123 ^ 2 ∧
     c123 ^ 2 = c132 ∧
     c132 ≠ 1 ∧
     s12 * s12 = 1 ∧
     s13 * s13 = 1 ∧
     ⁅s12 * s12, s13 * s13⁆ = 1 ∧
     s12 * s12 * s13 * s13 * s12⁻¹ * s12⁻¹ * s13⁻¹ * s13⁻¹ = 1 ∧
     s12 * s12 * s13 * s13 * s12⁻¹ * s12⁻¹ * s13⁻¹ * s13⁻¹ ≠
       ⁅s12, s13⁆ * ⁅s12, s13⁆ ∧
     ⁅s12, s13⁆ * ⁅s12, s13⁆ ≠ ⁅s12 * s12, s13 * s13⁆ ∧
     s13 * s12 ≠ s12 * s13) ∧
    -- the conclusion is false in general: a product of two commutators need
    -- not be a commutator, and the set of commutators need not be a subgroup
    (∃ (G : Type) (_ : Group G) (x y : G),
      x ∈ commutatorSet G ∧ y ∈ commutatorSet G ∧ x * y ∉ commutatorSet G) ∧
    (∃ (G : Type) (_ : Group G),
      ¬ ∃ H : Subgroup G, (H : Set G) = commutatorSet G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _
    rw [commutatorElement_def]
    group
  · intro G _
    exact one_mem_commutatorSet G
  · intro G _
    rfl
  · intro G _ a b
    refine ⟨?_, ?_, ?_⟩
    · rw [commutatorElement_def]
    · group
    · rw [commutatorElement_def]
  · intro G _ x hx
    rcases hx with ⟨a, b, rfl⟩
    refine ⟨b, a, ?_⟩
    rw [commutatorElement_def, commutatorElement_def]
    group
  · intro G _ a b c d
    rw [commutatorElement_def, commutatorElement_def]
    group
  · intro G _ x y
    group
  · intro G _ a b c d
    refine ⟨?_, ?_, ?_, ?_⟩
    · group
    · group
    · rw [commutatorElement_def]
    · group
  · intro G _ S
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨H.one_mem, fun x hx => H.inv_mem hx, fun x hx y hy => H.mul_mem hx hy⟩
    · rintro ⟨h1, hinv, hmul⟩
      exact ⟨{ carrier := S, one_mem' := h1, mul_mem' := fun hx hy => hmul _ hx _ hy, inv_mem' := fun hx => hinv _ hx }, rfl⟩
  · intro h
    let a : Equiv.Perm (ULift (Fin 3)) :=
      Equiv.swap (ULift.up (0 : Fin 3)) (ULift.up 1)
    let b : Equiv.Perm (ULift (Fin 3)) :=
      Equiv.swap (ULift.up (0 : Fin 3)) (ULift.up 2)
    have ha2 : a * a = 1 := by
      ext x; rcases x with ⟨i⟩; fin_cases i <;> simp [a, Equiv.swap_apply_def]
    have hb2 : b * b = 1 := by
      ext x; rcases x with ⟨i⟩; fin_cases i <;> simp [b, Equiv.swap_apply_def]
    have hainv : a⁻¹ = a := by
      ext x; rcases x with ⟨i⟩; fin_cases i <;> simp [a, Equiv.swap_apply_def]
    have hbinv : b⁻¹ = b := by
      ext x; rcases x with ⟨i⟩; fin_cases i <;> simp [b, Equiv.swap_apply_def]
    have hact : (a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹) (ULift.up (0 : Fin 3)) =
        ULift.up (2 : Fin 3) := by
      rw [hainv, hbinv]
      simp [a, b, Equiv.swap_apply_def]
    have hne : a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ ≠ 1 := by
      intro he
      have h0 := congrArg (fun p : Equiv.Perm (ULift (Fin 3)) => p (ULift.up (0 : Fin 3))) he
      rw [hact] at h0
      have h0' := congrArg ULift.down h0
      simp at h0'
    have hright : a * a * b * b * a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ = 1 := by
      rw [hainv, hbinv]
      simp only [mul_assoc, ha2, hb2, one_mul, mul_one]
    have hS := h (G := Equiv.Perm (ULift (Fin 3))) a b a b
    rw [hright] at hS
    exact hne hS
  · refine ⟨comm_s12_s13, commprod_eq, c123_sq, c132_ne_one, s12_sq, s13_sq, ?_,
      step4_expr_eq_one, step4_expr_ne_commprod, commprod_ne, s13_mul_s12_ne⟩
    rw [s12_sq, s13_sq, commutatorElement_def]
    simp
  · exact exists_counterexample
  · rcases exists_counterexample with ⟨G, inst, x, y, hx, hy, hxy⟩
    letI : Group G := inst
    refine ⟨G, inst, ?_⟩
    rintro ⟨H, hH⟩
    have hxH : x ∈ (H : Set G) := by rw [hH]; exact hx
    have hyH : y ∈ (H : Set G) := by rw [hH]; exact hy
    have hxyH : x * y ∈ (H : Set G) := H.mul_mem hxH hyH
    rw [hH] at hxyH
    exact hxy hxyH

end Arche.Lessons.EasyPieces.CommutatorsNotClosed
