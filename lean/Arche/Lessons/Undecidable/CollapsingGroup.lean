import Arche.Lessons.Undecidable.Collapse

/-! Steps 3 and 4 of grp.undecidable.adian-rabin.proof: the generators and relations of `D_w`. -/
namespace Arche.Lessons.Undecidable.CollapsingGroup
open Monoid Shared Collapse

section code
variable (n : ℕ)

/-- `a⁻¹ b a = c⁻¹ b⁻¹ c b c`, where `a`, `b`, `c` have the numbers `n`, `n + 1`, `n + 2`. -/
def rel₁ : Word := neg n 1 ++ pos (n+1) 1 ++ pos n 1 ++
  inv (neg (n+2) 1 ++ neg (n+1) 1 ++ pos (n+2) 1 ++ pos (n+1) 1 ++ pos (n+2) 1)
/-- `a⁻² b⁻¹ a b a² = c⁻² b⁻¹ c b c²`. -/
def rel₂ : Word := neg n 2 ++ neg (n+1) 1 ++ pos n 1 ++ pos (n+1) 1 ++ pos n 2 ++
  inv (neg (n+2) 2 ++ neg (n+1) 1 ++ pos (n+2) 1 ++ pos (n+1) 1 ++ pos (n+2) 2)
/-- `a⁻³ w b w⁻¹ b⁻¹ a³ = c⁻³ b c³`. -/
def rel₃ (w : Word) : Word := neg n 3 ++ w ++ pos (n+1) 1 ++ inv w ++ neg (n+1) 1 ++ pos n 3 ++
  inv (neg (n+2) 3 ++ pos (n+1) 1 ++ pos (n+2) 3)
/-- `a^-(3+i) xᵢ b a^(3+i) = c^-(3+i) b c^(3+i)`. The generators of `C` are numbered from `0`, so
the exponent is `i + 4`. -/
def rel₄ (i : ℕ) : Word := neg n (i+4) ++ pos i 1 ++ pos (n+1) 1 ++ pos n (i+4) ++
  inv (neg (n+2) (i+4) ++ pos (n+1) 1 ++ pos (n+2) (i+4))
end code

/-- The generators and relations of `D_w`. The letters `a`, `b`, `c` follow the generators of `C`. -/
def D (p : Code) (w : Word) : Code :=
  (p.1 + 3, p.2 ++ rel₁ p.1 :: rel₂ p.1 :: rel₃ p.1 w :: (List.range p.1).map (rel₄ p.1))

lemma D_wf {p : Code} (hp : WF p) {w : Word} (hw : ∀ l ∈ w, l.1 < p.1) : WF (D p w) := by
  have hi : ∀ l ∈ inv w, l.1 < p.1 := by
    intro l hl; obtain ⟨a, ha, e⟩ := mem_inv hl; rw [← e]; exact hw a ha
  have big (u : Word) (h : ∀ l ∈ u, l.1 < p.1 + 3) : ∀ l ∈ inv u, l.1 < p.1 + 3 := by
    intro l hl; obtain ⟨a, ha, e⟩ := mem_inv hl; rw [← e]; exact h a ha
  intro r hr
  simp only [D, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with hr | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · intro l hl; exact (hp r hr l hl).trans (by simp [D])
  all_goals
    intro l hl
    simp only [rel₁, rel₂, rel₃, rel₄, List.mem_append] at hl
    simp only [D]
  · rcases hl with ((hl | hl) | hl) | hl
    on_goal 4 => exact big _ (by simp [neg, pos]) l hl
    all_goals (simp only [neg, pos, List.mem_replicate] at hl; rw [hl.2]; dsimp; omega)
  · rcases hl with ((((hl | hl) | hl) | hl) | hl) | hl
    on_goal 6 => exact big _ (by simp [neg, pos]) l hl
    all_goals (simp only [neg, pos, List.mem_replicate] at hl; rw [hl.2]; dsimp; omega)
  · rcases hl with (((((hl | hl) | hl) | hl) | hl) | hl) | hl
    on_goal 7 => exact big _ (by simp [neg, pos]) l hl
    on_goal 2 => have := hw l hl; omega
    on_goal 3 => have := hi l hl; omega
    all_goals (simp only [neg, pos, List.mem_replicate] at hl; rw [hl.2]; dsimp; omega)
  · rcases hl with (((hl | hl) | hl) | hl) | hl
    on_goal 5 => exact big _ (by simp [neg, pos]) l hl
    all_goals (simp only [neg, pos, List.mem_replicate] at hl; rw [hl.2]; dsimp; omega)

section relations
variable {H : Type*} [Group H] (e : ℕ → H)

/-- What the relations of `D_w` say about values `e i` of the generators. -/
lemma relations_iff (p : Code) (w : Word) :
    let a := e p.1; let b := e (p.1 + 1); let c := e (p.1 + 2)
    (∀ r ∈ (D p w).2, ev e r = 1) ↔ (∀ r ∈ p.2, ev e r = 1) ∧
      a⁻¹ * b * a = c⁻¹ * b⁻¹ * c * b * c ∧
      (a ^ 2)⁻¹ * b⁻¹ * a * b * a ^ 2 = (c ^ 2)⁻¹ * b⁻¹ * c * b * c ^ 2 ∧
      (a ^ 3)⁻¹ * ev e w * b * (ev e w)⁻¹ * b⁻¹ * a ^ 3 = (c ^ 3)⁻¹ * b * c ^ 3 ∧
      ∀ i < p.1, (a ^ (i + 4))⁻¹ * e i * b * a ^ (i + 4) = (c ^ (i + 4))⁻¹ * b * c ^ (i + 4) := by
  intro a b c
  have h (u v : H) : u * v⁻¹ = 1 ↔ u = v := mul_inv_eq_one
  simp only [D, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, or_imp, forall_and,
    forall_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, rel₁, rel₂, rel₃, rel₄,
    ev_append, ev_inv, ev_pos, ev_neg, pow_one, h]
  rfl
end relations

/-- The natural homomorphism from `C` to `D_w`. -/
def nat (p : Code) (hp : WF p) (w : Word) : Grp p →* Grp (D p w) :=
  lift p (fun i => if i < p.1 then gen (D p w) i else 1) (fun i hi => ite_eq_right (by omega)) (by
    intro r hr
    rw [ev_congr r (e' := gen (D p w)) (fun l hl => ite_eq_left (hp r hr l hl))]
    exact relation _ (List.mem_append_left _ hr))

lemma nat_gen (p : Code) (hp : WF p) (w : Word) (i : ℕ) (hi : i < p.1) :
    nat p hp w (gen p i) = gen (D p w) i := by simp [nat, hi]

/-- Step 4. If `w = 1` in `C`, then `D_w` is trivial. -/
theorem trivial (p : Code) (hp : WF p) (w : Word) (hw : ∀ l ∈ w, l.1 < p.1) (h : ev (gen p) w = 1) :
    Subsingleton (Grp (D p w)) := by
  let e := gen (D p w)
  obtain ⟨hR, h1, h2, h3, h4⟩ := (relations_iff e p w).mp fun r hr => relation _ hr
  -- the relations of `C` hold in `D_w`, so `w = 1` there
  have hw1 : ev e w = 1 := by
    have := congrArg (nat p hp w) h
    rw [map_one, map_ev] at this
    rw [← this]
    exact ev_congr w fun l hl => (nat_gen p hp w _ (hw l hl)).symm
  have hb : e (p.1 + 1) = 1 := by
    rw [hw1] at h3
    have : (e (p.1 + 2) ^ 3)⁻¹ * e (p.1 + 1) * e (p.1 + 2) ^ 3 = 1 := by rw [← h3]; group
    simpa [mul_assoc, inv_mul_eq_one] using this
  have hx (i : ℕ) (hi : i < p.1) : e i = 1 := by
    have := h4 i hi
    rw [hb] at this
    simpa [mul_assoc, inv_mul_eq_one] using this
  have hc : e (p.1 + 2) = 1 := by
    rw [hb] at h1
    simpa using h1.symm
  have ha : e p.1 = 1 := by
    rw [hb, hc] at h2
    simpa [mul_assoc, inv_mul_eq_one] using h2
  have : (⊤ : Subgroup (Grp (D p w))) = ⊥ := by
    rw [← generated, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨i, hi, rfl⟩
    have : i < p.1 + 3 := hi
    rcases (by omega : i < p.1 ∨ i = p.1 ∨ i = p.1 + 1 ∨ i = p.1 + 2) with h | rfl | rfl | rfl
    · exact hx i h
    · exact ha
    · exact hb
    · exact hc
  exact Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top this.symm)

/-- The two groups of the amalgam. -/
abbrev Side (C : Type) [Group C] : Bool → Type
  | true => P C
  | false => Q

instance (C : Type) [Group C] : ∀ s, Group (Side C s)
  | true => inferInstanceAs (Group (P C))
  | false => inferInstanceAs (Group Q)

/-- Step 3. If `w ≠ 1` in `C`, then `C` is isomorphic to a subgroup of `D_w`. -/
theorem embeds (p : Code) (hp : WF p) (w : Word) (hw : ∀ l ∈ w, l.1 < p.1)
    (h : ev (gen p) w ≠ 1) : Function.Injective (nat p hp w) := by
  let C := Grp p
  let x : ℕ → C := gen p
  let u : ℕ → P C := fun j => (g j)⁻¹ * z (ev x w) x j * g j
  let v : ℕ → Q := fun j => (Collapse.h j)⁻¹ * y j * Collapse.h j
  -- the isomorphism of the two free subgroups gives an amalgam
  let φ : ∀ s, FreeGroup (Fin (p.1 + 4)) →* Side C s
    | true => FreeGroup.lift fun j => u j
    | false => FreeGroup.lift fun j => v j
  have hφ : ∀ s, Function.Injective (φ s)
    | true => firstFree x h p.1
    | false => secondFree p.1
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
  let ι (s : Bool) : Side C s →* PushoutI φ := PushoutI.of s
  have hι (s : Bool) : Function.Injective (ι s) :=
    (Trees.AmalgamNormalForm.factors d s (!s) (by simp)).1
  have glue (j : ℕ) (hj : j < p.1 + 4) : ι true (u j) = ι false (v j) := by
    have e1 : φ true (FreeGroup.of ⟨j, hj⟩) = u j := FreeGroup.lift_apply_of
    have e2 : φ false (FreeGroup.of ⟨j, hj⟩) = v j := FreeGroup.lift_apply_of
    rw [← e1, ← e2]
    exact (PushoutI.of_apply_eq_base φ true _).trans (PushoutI.of_apply_eq_base φ false _).symm
  let A := ι true (l false 1); let B := ι true (l true 1); let K := ι false (m true 1)
  have hB : B = ι false (m false 1) := by
    have h0 : (g 0 : P C) = 1 := by simpa [g] using l_zero (C := C) false
    have h1 : Collapse.h 0 = 1 := by simp [Collapse.h, Mid, m]
    have := glue 0 (by omega)
    simp only [u, v, h0, h1, inv_one, one_mul, mul_one] at this
    simpa [z, y, Mid] using this
  let e : ℕ → PushoutI φ := fun i =>
    if i < p.1 then ι true (c (x i)) else if i = p.1 then A else if i = p.1 + 1 then B
      else if i = p.1 + 2 then K else 1
  have ex (i : ℕ) (hi : i < p.1) : e i = ι true (c (x i)) := ite_eq_left hi
  have ea : e p.1 = A := by simp [e]
  have eb : e (p.1 + 1) = B := by simp [e]
  have ec : e (p.1 + 2) = K := by simp [e]
  have ew (r : Word) (hr : ∀ l ∈ r, l.1 < p.1) : ev e r = ι true (c (ev x r)) := by
    rw [c, map_ev, map_ev]
    exact ev_congr r fun l hl => ex _ (hr l hl)
  have pa (k : ℕ) : ι true (l false k) = A ^ k := by
    rw [← map_pow, ← zpow_natCast, l_zpow, one_mul]
  have pc (k : ℕ) : ι false (m true k) = K ^ k := by
    rw [← map_pow, ← zpow_natCast, m_zpow, one_mul]
  have pa' (k : ℕ) (z : ℤ) (hz : z = k) : ι true (l false z) = A ^ k := hz ▸ pa k
  have pc' (k : ℕ) (z : ℤ) (hz : z = k) : ι false (m true z) = K ^ k := hz ▸ pc k
  -- the relations of `D_w` hold in the amalgam
  have rels : ∀ r ∈ (D p w).2, ev e r = 1 := by
    refine (relations_iff e p w).mpr ?_
    simp only [ea, eb, ec]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have : ev x r = 1 := relation p hr
      rw [ew r (hp r hr), this, c, map_one, map_one]
    · have := glue 1 (by omega)
      simp only [u, v, g, z, y, Collapse.h, Mid, map_mul, map_inv] at this
      simpa [← hB, B, K, mul_assoc] using this
    · have := glue 2 (by omega)
      simp only [u, v, g, z, y, Collapse.h, Mid, map_mul, map_inv] at this
      simpa [← hB, B, K, A, pa' 2 2 rfl, pc' 2 2 rfl, mul_assoc] using this
    · have := glue 3 (by omega)
      simp only [u, v, g, z, y, Collapse.h, Mid, map_mul, map_inv] at this
      rw [ew w hw]
      simpa [← hB, B, K, pa' 3 3 rfl, pc' 3 3 rfl, mul_assoc] using this
    · intro i hi
      have := glue (i + 4) (by omega)
      simp only [u, v, g, z, y, Collapse.h, Mid, map_mul, map_inv] at this
      rw [ex i hi]
      simpa [← hB, B, K, pa' (i + 4) (i + 4) (by simp), pc' (i + 4) (i + 4) (by simp),
        mul_assoc] using this
  let f : Grp (D p w) →* PushoutI φ := lift _ e (by
    intro i hi
    have hi : p.1 + 3 ≤ i := hi
    simp only [e]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]) rels
  have comp : f.comp (nat p hp w) = (ι true).comp (CoprodI.of (M := Fac C) (i := none)) := by
    apply hom_ext
    intro i hi
    simp only [MonoidHom.comp_apply, nat_gen p hp w i hi, f, lift_gen, ex i hi]
    rfl
  have inj : Function.Injective (f.comp (nat p hp w)) := by
    rw [comp]
    exact (hι true).comp (CoprodI.of_injective (M := Fac C) none)
  exact Function.Injective.of_comp (f := f) inj

end Arche.Lessons.Undecidable.CollapsingGroup
