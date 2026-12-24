import Arche.Lessons.Braids.TemperleyLieb
import Arche.Lessons.Braids.Action
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

namespace Arche.Lessons.Braids.Jones
open TemperleyLieb LaurentPolynomial

/-! ### Counting closed curves

A picture is a set of points with arcs between them. Its curves are the classes of points that are
connected by arcs. In all pictures below each point is the end of two arcs, so the curves are
closed. -/

/-- The number of connected pieces of a picture with the points `V` and the arcs `r`. -/
noncomputable def pieces {V : Type} (r : V → V → Prop) : ℕ := Nat.card (Quot r)

section pieces
variable {V W : Type} {r : V → V → Prop} {s : W → W → Prop}

/-- Two pictures with maps in both directions that respect the pieces have equally many pieces. -/
lemma pieces_eq (f : V → W) (g : W → V)
    (hf : ∀ a b, r a b → Quot.mk s (f a) = Quot.mk s (f b))
    (hg : ∀ a b, s a b → Quot.mk r (g a) = Quot.mk r (g b))
    (gf : ∀ a, Quot.mk r (g (f a)) = Quot.mk r a)
    (fg : ∀ a, Quot.mk s (f (g a)) = Quot.mk s a) : pieces r = pieces s :=
  Nat.card_congr
    { toFun := Quot.lift (fun a => Quot.mk s (f a)) hf
      invFun := Quot.lift (fun a => Quot.mk r (g a)) hg
      left_inv := by rintro ⟨a⟩; exact gf a
      right_inv := by rintro ⟨a⟩; exact fg a }

/-- The same with one additional piece, the one of `o`. -/
lemma pieces_succ [Finite W] (f : V → Option W) (g : W → V) (o : V)
    (hf : ∀ a b, r a b → (f a).map (Quot.mk s) = (f b).map (Quot.mk s))
    (hg : ∀ a b, s a b → Quot.mk r (g a) = Quot.mk r (g b))
    (gf : ∀ a w, f a = some w → Quot.mk r (g w) = Quot.mk r a)
    (go : ∀ a, f a = none → Quot.mk r o = Quot.mk r a)
    (fg : ∀ a, f (g a) = some a) (fo : f o = none) : pieces r = pieces s + 1 := by
  have : Finite (Quot s) := Finite.of_surjective _ Quot.mk_surjective
  rw [pieces, pieces, ← Finite.card_option]
  exact Nat.card_congr
    { toFun := Quot.lift (fun a => (f a).map (Quot.mk s)) hf
      invFun := fun x => x.elim (Quot.mk r o) (Quot.lift (fun a : W => Quot.mk r (g a)) hg)
      left_inv := by
        rintro ⟨a⟩
        change ((f a).map (Quot.mk s)).elim _ _ = _
        cases h : f a with
        | none => exact go a h
        | some w => exact gf a w h
      right_inv := by
        rintro (_ | a)
        · change (f o).map _ = _; rw [fo]; rfl
        · obtain ⟨a⟩ := a
          change (f (g a)).map _ = _; rw [fg]; rfl }

lemma pieces_pos [Finite V] [Nonempty V] : 1 ≤ pieces r := by
  have : Finite (Quot r) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot r) := ‹Nonempty V›.map (Quot.mk r)
  exact Nat.card_pos

end pieces

variable {n : ℕ}

/-- The arcs of two pairings of the same points. -/
def Joined (q q' : Pairing n) (x y : Fin (2 * n)) : Prop := q x = y ∨ q' x = y

/-- `|q ∪ q'|`: the number of closed curves if all points are joined according to both pairings. -/
noncomputable def loops (q q' : Pairing n) : ℕ := pieces (Joined q q')

/-! ### One layer of a picture -/

section layer
variable {W : Type} (s : W → W → Prop) (ι : ℕ → W) (P : ℕ → Prop) [DecidablePred P]
  (q : Pairing n) (i : ℕ)

/-- The arcs of a pairing are added to a picture. The point `x` of the pairing is `ι x`. -/
inductive Glue (q : Pairing n) : W → W → Prop
  | old {a b} (h : s a b) : Glue q a b
  | arc (x) (h : x < 2 * n) : Glue q (ι x) (ι (q x))

/-- The new point that belongs to `x`. Only the points with `P` are doubled. -/
def new (x : ℕ) : W ⊕ {x // P x} := if h : P x then .inr ⟨x, h⟩ else .inl (ι x)

/-- Between the picture and the arcs of the pairing a layer is inserted. It joins `x` with its new
point, except for `i` and `i+1`: these are joined with each other, and so are their new points. -/
inductive Layer : W ⊕ {x // P x} → W ⊕ {x // P x} → Prop
  | old {a b} (h : s a b) : Layer (.inl a) (.inl b)
  | arc (x) (h : x < 2 * n) : Layer (new ι P x) (new ι P (q x))
  | across (x) (h : P x) (h1 : x ≠ i) (h2 : x ≠ i + 1) : Layer (.inl (ι x)) (new ι P x)
  | below : Layer (.inl (ι i)) (.inl (ι (i + 1)))
  | above : Layer (new ι P i) (new ι P (i + 1))

variable {s ι P q i}

/-- A layer changes the pairing into the one of `E_i q`, and a closed curve is split off if `i` and
`i+1` are paired in `q`. -/
lemma layer_pieces [Finite W] (hi : i + 1 < 2 * n) (p0 : P i) (p1 : P (i + 1)) :
    pieces (Layer s ι P q i) =
      pieces (Glue s ι (cup i hi q)) + if q i = i + 1 then 1 else 0 := by
  have inv := q.inv
  have m0 := (q.moves i).2 (by omega)
  have m1 := (q.moves (i + 1)).2 hi
  have cross : ∀ x, x ≠ i → x ≠ i + 1 →
      Quot.mk (Layer s ι P q i) (.inl (ι x)) = Quot.mk _ (new ι P x) := by
    intro x h1 h2
    by_cases h : P x
    · exact Quot.sound (.across x h h1 h2)
    · rw [new, dite_eq_right h]
  have arc : ∀ x, x < 2 * n →
      Quot.mk (Layer s ι P q i) (new ι P x) = Quot.mk _ (new ι P (q x)) :=
    fun x h => Quot.sound (.arc x h)
  have above : Quot.mk (Layer s ι P q i) (new ι P i) = Quot.mk _ (new ι P (i + 1)) :=
    Quot.sound .above
  have below : Quot.mk (Layer s ι P q i) (.inl (ι i)) = Quot.mk _ (.inl (ι (i + 1))) :=
    Quot.sound .below
  by_cases hq : q i = i + 1
  · -- the points `i`, `i+1` are paired
    have hq' : q (i + 1) = i := by rw [← hq, inv]
    rw [cup_of_eq hi hq, ite_eq_left hq]
    let F : ℕ → Option W := fun x => if x = i ∨ x = i + 1 then none else some (ι x)
    let f : W ⊕ {x // P x} → Option W := Sum.elim some fun x => F x
    have fnew : ∀ x, f (new ι P x) = F x := by
      intro x
      by_cases h : P x
      · rw [new, dite_eq_left h]; rfl
      · rw [new, dite_eq_right h]
        have : ¬ (x = i ∨ x = i + 1) := by rintro (rfl | rfl) <;> contradiction
        exact (ite_eq_right this).symm
    refine pieces_succ f .inl (new ι P i) ?_ ?_ ?_ ?_ (fun _ => rfl)
      (by rw [fnew]; simp [F])
    · rintro a b (h | ⟨x, h⟩ | ⟨x, h, h1, h2⟩ | _ | _)
      · exact congrArg some (Quot.sound (.old h))
      · rw [fnew, fnew]
        by_cases hx : x = i ∨ x = i + 1
        · have : q x = i ∨ q x = i + 1 := by rcases hx with rfl | rfl <;> simp [hq, hq']
          simp [F, hx, this]
        · have : ¬ (q x = i ∨ q x = i + 1) := by grind
          simp only [F, hx, this, ↓reduceIte, Option.map_some]
          exact congrArg some (Quot.sound (.arc x h))
      · rw [fnew]; simp [F, h1, h2, f]
      · have := Quot.sound (r := Glue s ι q) (.arc i (by omega))
        rw [hq] at this; exact congrArg some this
      · rw [fnew, fnew]; simp [F]
    · rintro a b (h | ⟨x, h⟩)
      · exact Quot.sound (.old h)
      · by_cases h1 : x = i
        · subst h1; rw [hq]; exact below
        by_cases h2 : x = i + 1
        · subst h2; rw [hq']; exact below.symm
        rw [cross x h1 h2, cross (q x) (by grind) (by grind)]; exact arc x h
    · rintro (a | x) w h
      · cases h; rfl
      · change F x = some w at h
        have hx : ¬ (x.val = i ∨ x.val = i + 1) := fun hx => by simp [F, hx] at h
        simp only [F, hx, ↓reduceIte, Option.some.injEq] at h
        push Not at hx
        rw [← h, cross x hx.1 hx.2, new, dite_eq_left x.2]
    · rintro (a | x) h
      · cases h
      · change F x = none at h
        have hx : x.val = i ∨ x.val = i + 1 := by by_contra hx; simp [F, hx] at h
        have : new ι P x.val = .inr x := by rw [new, dite_eq_left x.2]
        rw [← this]
        rcases hx with hx | hx
        · rw [hx]
        · rw [hx]; exact above
  · -- they are not paired
    rw [ite_eq_right hq, add_zero]
    have hq' : q (i + 1) ≠ i := fun e => hq (by have := inv (i + 1); rwa [e] at this)
    let F : ℕ → W := fun x => if x = i then ι (q i) else if x = i + 1 then ι (q (i + 1)) else ι x
    let f : W ⊕ {x // P x} → W := Sum.elim id fun x => F x
    have fnew : ∀ x, f (new ι P x) = F x := by
      intro x
      by_cases h : P x
      · rw [new, dite_eq_left h]; rfl
      · rw [new, dite_eq_right h]
        have h1 : x ≠ i := by rintro rfl; contradiction
        have h2 : x ≠ i + 1 := by rintro rfl; contradiction
        simp [F, h1, h2, f]
    have c0 : cup i hi q i = i + 1 := cup_self hi q
    have c1 : cup i hi q (q i) = q (i + 1) := by simp only [cup_apply, join]; grind
    have edge : ∀ x, x < 2 * n → Quot.mk (Glue s ι (cup i hi q)) (ι x) =
        Quot.mk _ (ι (cup i hi q x)) := fun x h => Quot.sound (.arc x h)
    refine pieces_eq f .inl ?_ ?_ ?_ (fun _ => rfl)
    · rintro a b (h | ⟨x, h⟩ | ⟨x, h, h1, h2⟩ | _ | _)
      · exact Quot.sound (.old h)
      · rw [fnew, fnew]
        by_cases h1 : x = i
        · subst h1; simp [F, hq, m0]
        by_cases h2 : x = i + 1
        · subst h2; simp [F, hq', m1]
        by_cases h3 : q x = i
        · have : x = q i := by rw [← h3, inv]
          subst this; simp [F, h1, h2, inv]
        by_cases h4 : q x = i + 1
        · have : x = q (i + 1) := by rw [← h4, inv]
          subst this; simp [F, h1, h2, inv]
        have : cup i hi q x = q x := by simp only [cup_apply, join]; grind
        simp only [F, h1, h2, h3, h4, ↓reduceIte]
        rw [edge x h, this]
      · rw [fnew]; simp [F, h1, h2, f]
      · have := edge i (by omega)
        rwa [c0] at this
      · rw [fnew, fnew]
        have := edge (q i) (q.lt (by omega))
        rw [c1] at this
        simpa [F] using this
    · rintro a b (h | ⟨x, h⟩)
      · exact Quot.sound (.old h)
      · -- the four points that change their partner, and the others
        have key : Quot.mk (Layer s ι P q i) (.inl (ι (q i))) =
            Quot.mk _ (.inl (ι (q (i + 1)))) := by
          rw [cross (q i) m0 hq, cross (q (i + 1)) hq' m1, ← arc i (by omega), above,
            arc (i + 1) hi]
        by_cases h1 : x = i
        · subst h1; rw [c0]; exact below
        by_cases h2 : x = i + 1
        · subst h2
          have : cup i hi q (i + 1) = i := by simp [join]
          rw [this]; exact below.symm
        by_cases h3 : x = q i
        · subst h3; rw [c1]; exact key
        by_cases h4 : x = q (i + 1)
        · have : cup i hi q x = q i := by simp only [cup_apply, join]; grind
          rw [this, h4]; exact key.symm
        have : cup i hi q x = q x := by simp only [cup_apply, join]; grind
        rw [this, cross x h1 h2, cross (q x) (by grind) (by grind)]; exact arc x h
    · rintro (a | x)
      · rfl
      · have hx : new ι P x.val = .inr x := by rw [new, dite_eq_left x.2]
        change Quot.mk _ (Sum.inl (F x)) = _
        rw [← hx]
        by_cases h1 : x.val = i
        · rw [h1]; simp only [F, ↓reduceIte]; rw [cross _ m0 hq, ← arc i (by omega)]
        by_cases h2 : x.val = i + 1
        · rw [h2]; simp only [F, ↓reduceIte, Nat.succ_ne_self]
          rw [cross _ hq' m1, ← arc (i + 1) hi]
        simp only [F, h1, h2, ↓reduceIte]
        exact cross _ h1 h2

end layer
/-! ### Step 1: the symmetric form -/

/-- The point of the picture that belongs to a number. -/
def pt (hn : 1 ≤ n) (x : ℕ) : Fin (2 * n) := ⟨x % (2 * n), Nat.mod_lt _ (by omega)⟩

lemma pt_val (hn : 1 ≤ n) (x : Fin (2 * n)) : pt hn x = x := Fin.ext (Nat.mod_eq_of_lt x.2)

lemma pt_coe (hn : 1 ≤ n) {x : ℕ} (h : x < 2 * n) : (pt hn x).val = x := Nat.mod_eq_of_lt h

/-- The arcs of one pairing. -/
def Arcs (q : Pairing n) (x y : Fin (2 * n)) : Prop := q x = y

lemma loops_glue (hn : 1 ≤ n) (q q' : Pairing n) :
    loops q q' = pieces (Glue (Arcs q') (pt hn) q) := by
  refine pieces_eq id id ?_ ?_ (fun _ => rfl) (fun _ => rfl)
  · rintro a b (h | h)
    · have := Quot.sound (r := Glue (Arcs q') (pt hn) q) (.arc a.val a.2)
      rwa [pt_val, h, pt_val] at this
    · exact Quot.sound (.old h)
  · rintro a b (h | ⟨x, h⟩)
    · exact Quot.sound (.inr h)
    · refine Quot.sound (.inl ?_)
      change q (pt hn x).val = (pt hn (q x)).val
      rw [pt_coe hn h, pt_coe hn (q.lt h)]

lemma new_all (hn : 1 ≤ n) {x : ℕ} (h : x < 2 * n) :
    new (pt hn) (· < 2 * n) x = .inr ⟨x, h⟩ := dite_eq_left h

/-- Step 1. The picture in which the curves of `q ∪ q'` are cut at `i` and `i+1`, and the two ends
of each side are joined, does not depend on the order of `q` and `q'`. -/
lemma cut_symm (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < 2 * n) (q q' : Pairing n) :
    pieces (Layer (Arcs q') (pt hn) (· < 2 * n) q i) =
      pieces (Layer (Arcs q) (pt hn) (· < 2 * n) q' i) := by
  -- the two sides are exchanged
  let f : Fin (2 * n) ⊕ {x // x < 2 * n} → Fin (2 * n) ⊕ {x // x < 2 * n} :=
    Sum.elim (fun x => .inr ⟨x, x.2⟩) (fun x => .inl ⟨x, x.2⟩)
  have ff : ∀ a, f (f a) = a := by rintro (a | a) <;> rfl
  have fnew : ∀ x, x < 2 * n → f (new (pt hn) (· < 2 * n) x) = .inl (pt hn x) := by
    intro x h
    rw [new_all hn h]; exact congrArg Sum.inl (Fin.ext (pt_coe hn h).symm)
  have fold : ∀ x, x < 2 * n → f (.inl (pt hn x)) = new (pt hn) (· < 2 * n) x := by
    intro x h; rw [← fnew x h, ff]
  have half : ∀ (q q' : Pairing n) a b, Layer (Arcs q') (pt hn) (· < 2 * n) q i a b →
      Quot.mk (Layer (Arcs q) (pt hn) (· < 2 * n) q' i) (f a) = Quot.mk _ (f b) := by
    rintro q q' a b (h | ⟨x, h⟩ | ⟨x, h, h1, h2⟩ | _ | _)
    · rename_i a b
      have := Quot.sound (r := Layer (Arcs q) (pt hn) (· < 2 * n) q' i) (.arc a.val a.2)
      rw [show q' a = b from h, new_all hn a.2, new_all hn b.2] at this
      exact this
    · rw [fnew x h, fnew _ (q.lt h)]
      refine Quot.sound (.old ?_)
      rw [Arcs, pt_coe hn h, pt_coe hn (q.lt h)]
    · rw [fnew x h, fold x h]; exact (Quot.sound (.across x h h1 h2)).symm
    · rw [fold i (by omega), fold (i + 1) hi]; exact Quot.sound .above
    · rw [fnew i (by omega), fnew (i + 1) hi]; exact Quot.sound .below
  exact pieces_eq f f (half q q') (half q' q) (fun a => by rw [ff]) (fun a => by rw [ff])

section form
variable {R : Type*} [CommRing R] (δ : R)

/-- The bilinear form with `⟨q, q'⟩ = δ^{|q ∪ q'|}`. -/
noncomputable def form (n : ℕ) : (Pairing n →₀ R) →ₗ[R] (Pairing n →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun q => Finsupp.linearCombination R fun q' => δ ^ loops q q'

@[simp] lemma form_single (q q' : Pairing n) :
    form δ n (Finsupp.single q 1) (Finsupp.single q' 1) = δ ^ loops q q' := by simp [form]

lemma loops_comm (q q' : Pairing n) : loops q q' = loops q' q :=
  pieces_eq id id (fun _ _ h => Quot.sound h.symm) (fun _ _ h => Quot.sound h.symm)
    (fun _ => rfl) (fun _ => rfl)

/-- Step 1. Both sides of the symmetry are `δ^l`. -/
lemma factor_loops (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < 2 * n) (q q' : Pairing n) :
    factor δ i q * δ ^ loops (cup i hi q) q' =
      δ ^ pieces (Layer (Arcs q') (pt hn) (· < 2 * n) q i) := by
  rw [layer_pieces hi (by omega) hi, ← loops_glue, factor]
  split_ifs <;> ring

/-- Step 1. `⟨E_i q, q'⟩ = ⟨q, E_i q'⟩`. -/
lemma form_E (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < 2 * n) (x y : Pairing n →₀ R) :
    form δ n (E δ i hi x) y = form δ n x (E δ i hi y) := by
  suffices (form δ n).comp (E δ i hi) = (form δ n).compl₂ (E δ i hi) from
    LinearMap.congr_fun (LinearMap.congr_fun this x) y
  apply ext_single; intro q
  apply ext_single; intro q'
  rw [LinearMap.comp_apply, LinearMap.compl₂_apply, E_single, E_single, map_smul, map_smul,
    LinearMap.smul_apply, form_single, form_single, one_mul, one_mul, smul_eq_mul, smul_eq_mul,
    factor_loops δ hn hi, loops_comm, factor_loops δ hn hi, cut_symm hn hi]

/-- The trace: `Σ_q a_q δ^{|q ∪ q₀|}` for `a q₀ = Σ_q a_q q`. -/
noncomputable def tr (n : ℕ) (δ : R) : TL n δ →ₗ[R] R :=
  (Finsupp.linearCombination R fun q => δ ^ loops q (parallel n)).comp (toPairing n δ)

lemma lin_eq (x : Pairing n →₀ R) :
    Finsupp.linearCombination R (fun q => δ ^ loops q (parallel n)) x =
      form δ n x (Finsupp.single (parallel n) 1) := by
  suffices Finsupp.linearCombination R (fun q => δ ^ loops q (parallel n)) =
      (form δ n).flip (Finsupp.single (parallel n) 1) from LinearMap.congr_fun this x
  apply ext_single; intro q; simp

lemma tr_eq (a : TL n δ) : tr n δ a =
    form δ n (TemperleyLieb.act n δ a (Finsupp.single (parallel n) 1))
      (Finsupp.single (parallel n) 1) := lin_eq δ _

/-- Step 2. `tr(ab) = tr(ba)`. -/
theorem tr_comm (hn : 1 ≤ n) (a b : TL n δ) : tr n δ (a * b) = tr n δ (b * a) := by
  induction a using tl_induction generalizing b with
  | scalar r => rw [Algebra.commutes]
  | gen i =>
    have hi := i.2
    have comm := LinearMap.congr_fun
      (E_comm_act δ (j := 2 * n - 2 - i) (by omega) (by omega) b) (Finsupp.single (parallel n) 1)
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at comm
    rw [tr_eq, tr_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, act_gen,
      form_E δ hn, E_parallel δ (by omega), ← form_E δ hn, comm]
  | mul a a' ha ha' => rw [mul_assoc, ha, mul_assoc, ha', mul_assoc]
  | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']

/-! ### Step 3: one more strand -/

/-- The homomorphism `TL_n → TL_{n+1}` with `e_i ↦ e_i`. -/
noncomputable def up (n : ℕ) (δ : R) : TL n δ →ₐ[R] TL (n + 1) δ :=
  tlLift δ (fun i => gen (n + 1) δ ⟨i, by omega⟩) (fun _ => gen_sq δ _)
    (fun _ _ h => gen_near δ _ _ h) (fun _ _ h => gen_far δ _ _ h)

@[simp] lemma up_gen (i : Fin (n - 1)) : up n δ (gen n δ i) = gen (n + 1) δ ⟨i, by omega⟩ :=
  tlLift_gen ..

/-- The pairing `q⁺`: the points `n` and `n+1` (in the numbering from `0`) are inserted and
paired. -/
def plus (q : Pairing n) : Pairing (n + 1) where
  f x := if x < n then (if q x < n then q x else q x + 2)
    else if x = n then n + 1 else if x = n + 1 then n
    else (if q (x - 2) < n then q (x - 2) else q (x - 2) + 2)
  inv x := by have := q.inv; grind
  moves x := by have := q.moves x; have := q.moves (x - 2); have := q.inv; grind
  noncrossing a b h1 h2 h3 := by
    have := q.noncrossing a b; have := q.noncrossing a (b - 2)
    have := q.noncrossing (a - 2) (b - 2); have := q.inv
    grind

lemma plus_apply (q : Pairing n) (x : ℕ) : plus q x =
    if x < n then (if q x < n then q x else q x + 2)
    else if x = n then n + 1 else if x = n + 1 then n
    else (if q (x - 2) < n then q (x - 2) else q (x - 2) + 2) := rfl

lemma plus_parallel : plus (parallel n) = parallel (n + 1) := by
  ext x; simp only [plus_apply, parallel_apply]; grind

lemma plus_cup {i : ℕ} (hi : i + 1 < n) (q : Pairing n) :
    cup i (by omega) (plus q) = plus (cup i (by omega) q) := by
  have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega)
  ext x; simp only [plus_apply, cup_apply, join]; grind

lemma plus_factor {i : ℕ} (hi : i + 1 < n) (q : Pairing n) :
    factor δ i (plus q) = factor δ i q := by
  simp only [factor, plus_apply]; grind

/-- The element `a q₀`, formed with one more strand, arises by `q ↦ q⁺`. -/
lemma act_up (a : TL n δ) (x : Pairing n →₀ R) :
    TemperleyLieb.act (n + 1) δ (up n δ a) (Finsupp.lmapDomain R R plus x) =
      Finsupp.lmapDomain R R plus (TemperleyLieb.act n δ a x) := by
  induction a using tl_induction generalizing x with
  | scalar r => simp [Algebra.algebraMap_eq_smul_one]
  | gen i =>
    have hi := i.2
    rw [up_gen, act_gen, act_gen]
    suffices (E δ i.val (by omega)).comp (Finsupp.lmapDomain R R (plus (n := n))) =
        (Finsupp.lmapDomain R R plus).comp (E δ i.val (by omega)) from LinearMap.congr_fun this x
    apply ext_single; intro q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, E_single, E_single, plus_cup (by omega), plus_factor δ (by omega),
      map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  | mul a b ha hb => rw [map_mul, map_mul, mul_apply_eq_comp, hb, ha, map_mul, mul_apply_eq_comp]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, map_add]

lemma act_up_parallel (a : TL n δ) :
    TemperleyLieb.act (n + 1) δ (up n δ a) (Finsupp.single (parallel (n + 1)) 1) =
      Finsupp.lmapDomain R R plus (TemperleyLieb.act n δ a (Finsupp.single (parallel n) 1)) := by
  rw [← act_up, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, plus_parallel]

/-- In `q⁺ ∪ q₀` there is one closed curve more than in `q ∪ q₀`. -/
lemma loops_plus (q : Pairing n) : loops (plus q) (parallel (n + 1)) = loops q (parallel n) + 1 := by
  let f : Fin (2 * (n + 1)) → Option (Fin (2 * n)) := fun x =>
    if h : x.val < n then some ⟨x, by omega⟩
    else if h' : x.val = n ∨ x.val = n + 1 then none else some ⟨x.val - 2, by omega⟩
  let g : Fin (2 * n) → Fin (2 * (n + 1)) := fun x =>
    if h : x.val < n then ⟨x, by omega⟩ else ⟨x.val + 2, by omega⟩
  have fg : ∀ a, f (g a) = some a := by
    intro a
    by_cases h : a.val < n
    · simp [f, g, h]
    · have h1 : ¬ a.val + 2 < n := by omega
      have h2 : ¬ (a.val + 2 = n ∨ a.val + 2 = n + 1) := by omega
      simp only [f, g, h, h1, h2, dite_false]; rfl
  have gf : ∀ a w, f a = some w → g w = a := by
    intro a w h
    simp only [f] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      simp [g, h1]
    · obtain rfl := Option.some.inj h
      have : ¬ a.val - 2 < n := by omega
      simp only [g, this, dite_false]; apply Fin.ext; simp only; omega
  have gplus : ∀ (p : Pairing n) (a b : Fin (2 * n)), p a = b → plus p (g a) = g b := by
    intro p a b h
    simp only [g, plus_apply]
    split_ifs <;> simp_all <;> grind
  have gplus' : ∀ (p : Pairing n) (a b : Fin (2 * n)), plus p (g a) = g b → p a = b := by
    intro p a b h
    have := gplus p a ⟨p a, p.lt a.2⟩ rfl
    have e : g ⟨p a, p.lt a.2⟩ = g b := Fin.ext (this.symm.trans h)
    have := congrArg f e
    rw [fg, fg] at this
    exact congrArg Fin.val (Option.some.inj this)
  have mid : ∀ a, f a = none ↔ a.val = n ∨ a.val = n + 1 := by
    intro a; simp only [f]; split_ifs <;> simp <;> omega
  refine pieces_succ f g ⟨n, by omega⟩ ?_ ?_ (fun a w h => by rw [gf a w h]) ?_ fg
    ((mid _).2 (.inl rfl))
  · -- every arc has either both ends in the middle, or none
    have main : ∀ p : Pairing n, ∀ a b : Fin (2 * (n + 1)), plus p a = b →
        (f a = none ∧ f b = none) ∨ ∃ x y, f a = some x ∧ f b = some y ∧ p x = y := by
      intro p a b h
      by_cases ha : a.val = n ∨ a.val = n + 1
      · refine .inl ⟨(mid a).2 ha, (mid b).2 ?_⟩
        rw [← h, plus_apply]; grind
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt (mid a).1 ha)
        have e := gf a x hx
        have : g ⟨p x, p.lt x.2⟩ = b := Fin.ext (by rw [← gplus p x _ rfl, e, h])
        exact .inr ⟨x, _, hx, by rw [← this, fg], rfl⟩
    rintro a b (h | h)
    · rcases main q a b h with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact congrArg some (Quot.sound (.inl h3))
    · rw [← plus_parallel] at h
      rcases main _ a b h with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact congrArg some (Quot.sound (.inr h3))
  · rintro a b (h | h)
    · exact Quot.sound (.inl (gplus q a b h))
    · refine Quot.sound (.inr ?_)
      rw [← plus_parallel]; exact gplus _ a b h
  · intro a ha
    rcases (mid a).1 ha with h | h
    · rw [show a = ⟨n, by omega⟩ from Fin.ext h]
    · refine Quot.sound (.inl ?_)
      rw [plus_apply, h]; simp

set_option maxHeartbeats 800000 in
/-- In `E_n q₀` the path from `n` to `n+3` (in the numbering of the atom) replaces a pair of
`q₀`. -/
lemma loops_plus_cup (hn : 1 ≤ n) (q : Pairing n) :
    loops (plus q) (cup (n - 1) (by omega) (parallel (n + 1))) = loops q (parallel n) := by
  let F : ℕ → ℕ := fun x => if x < n then x else if x = n then n - 1 else if x = n + 1 then n
    else x - 2
  let G : ℕ → ℕ := fun x => if x < n then x else x + 2
  have hF : ∀ x, x < 2 * (n + 1) → F x < 2 * n := by intro x h; simp only [F]; grind
  have hG : ∀ x, x < 2 * n → G x < 2 * (n + 1) := by intro x h; simp only [G]; grind
  let f : Fin (2 * (n + 1)) → Fin (2 * n) := fun x => ⟨F x, hF x x.2⟩
  let g : Fin (2 * n) → Fin (2 * (n + 1)) := fun x => ⟨G x, hG x x.2⟩
  have c : ∀ x, x < 2 * (n + 1) → cup (n - 1) (by omega) (parallel (n + 1)) x =
      if x = n - 1 then n else if x = n then n - 1 else if x = n + 1 then n + 2
        else if x = n + 2 then n + 1 else 2 * n + 1 - x := by
    intro x h; simp only [cup_apply, join, parallel_apply]; grind
  have e1 : Quot.mk (Joined q (parallel n)) ⟨n - 1, by omega⟩ = Quot.mk _ ⟨n, by omega⟩ :=
    Quot.sound (.inr (by simp only [parallel_apply]; grind))
  -- the path
  have s1 : Quot.mk (Joined (plus q) (cup (n - 1) (by omega) (parallel (n + 1))))
      ⟨n - 1, by omega⟩ = Quot.mk _ ⟨n, by omega⟩ :=
    Quot.sound (.inr (by rw [c _ (by omega)]; simp))
  have s2 : Quot.mk (Joined (plus q) (cup (n - 1) (by omega) (parallel (n + 1))))
      ⟨n, by omega⟩ = Quot.mk _ ⟨n + 1, by omega⟩ :=
    Quot.sound (.inl (by rw [plus_apply]; simp))
  have s3 : Quot.mk (Joined (plus q) (cup (n - 1) (by omega) (parallel (n + 1))))
      ⟨n + 1, by omega⟩ = Quot.mk _ ⟨n + 2, by omega⟩ :=
    Quot.sound (.inr (by rw [c _ (by omega)]; grind))
  refine pieces_eq f g ?_ ?_ ?_ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ (h | h)
    · simp only [plus_apply] at h
      by_cases h1 : a = n
      · have e2 : f ⟨a, ha⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by simp [f, F, h1])
        have e3 : f ⟨b, hb⟩ = ⟨n, by omega⟩ := Fin.ext (by simp [f, F, ← h, h1])
        rw [e2, e3]; exact e1
      by_cases h2 : a = n + 1
      · have e2 : f ⟨a, ha⟩ = ⟨n, by omega⟩ := Fin.ext (by simp [f, F, h2])
        have e3 : f ⟨b, hb⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by simp [f, F, ← h, h2])
        rw [e2, e3]; exact e1.symm
      · refine Quot.sound (.inl ?_)
        simp only [f, F]; grind
    · rw [c a ha] at h
      simp only at h
      by_cases h1 : a = n - 1 ∨ a = n ∨ a = n + 1 ∨ a = n + 2
      · refine congrArg _ (Fin.ext ?_)
        simp only [f, F]; grind
      · refine Quot.sound (.inr ?_)
        simp only [f, F, parallel_apply]; grind
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ (h | h)
    · refine Quot.sound (.inl ?_)
      simp only [g, G, plus_apply] at h ⊢; grind
    · simp only [parallel_apply] at h
      by_cases h1 : a = n - 1
      · have e2 : g ⟨a, ha⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by simp only [g, G]; grind)
        have e3 : g ⟨b, hb⟩ = ⟨n + 2, by omega⟩ := Fin.ext (by simp only [g, G]; grind)
        rw [e2, e3, s1, s2, s3]
      by_cases h2 : a = n
      · have e2 : g ⟨a, ha⟩ = ⟨n + 2, by omega⟩ := Fin.ext (by simp only [g, G]; grind)
        have e3 : g ⟨b, hb⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by simp only [g, G]; grind)
        rw [e2, e3, s1, s2, s3]
      · refine Quot.sound (.inr ?_)
        have := hG a ha
        simp only [g]
        rw [c _ this]; simp only [G]
        rw [ite_eq_left ha] at h
        split_ifs <;> omega
  · rintro ⟨a, ha⟩
    by_cases h1 : a = n
    · have e2 : g (f ⟨a, ha⟩) = ⟨n - 1, by omega⟩ := Fin.ext (by simp only [f, g, G, F]; grind)
      rw [e2, s1]; exact congrArg _ (Fin.ext h1.symm)
    by_cases h2 : a = n + 1
    · have e2 : g (f ⟨a, ha⟩) = ⟨n + 2, by omega⟩ := Fin.ext (by simp only [f, g, G, F]; grind)
      rw [e2, ← s3]; exact congrArg _ (Fin.ext h2.symm)
    · exact congrArg _ (Fin.ext (by simp only [f, g, G, F]; grind))
  · rintro ⟨a, ha⟩
    exact congrArg _ (Fin.ext (by simp only [f, g, G, F]; grind))

/-- `tr_n(1) = δ^n`. -/
theorem tr_one : tr n δ 1 = δ ^ n := by
  have : loops (parallel n) (parallel n) = n := by
    induction n with
    | zero =>
      have : IsEmpty (Quot (Joined (parallel 0) (parallel 0))) := ⟨by rintro ⟨x⟩; exact x.elim0⟩
      exact Nat.card_of_isEmpty
    | succ n ih =>
      have := loops_plus (parallel n)
      rwa [plus_parallel, ih] at this
  rw [tr_eq, map_one, one_apply_eq_self, form_single, this]

/-- The first rule for one more strand. -/
theorem tr_up (a : TL n δ) : tr (n + 1) δ (up n δ a) = δ * tr n δ a := by
  rw [tr_eq, act_up_parallel, tr_eq]
  generalize TemperleyLieb.act n δ a (Finsupp.single (parallel n) 1) = x
  suffices ((form δ (n + 1)).flip (Finsupp.single (parallel (n + 1)) 1)).comp
      (Finsupp.lmapDomain R R plus) = δ • (form δ n).flip (Finsupp.single (parallel n) 1) from
    LinearMap.congr_fun this x
  apply ext_single; intro q
  simp [Finsupp.mapDomain_single, loops_plus, pow_succ, mul_comm]

/-- The second rule for one more strand. -/
theorem tr_up_gen (hn : 1 ≤ n) (a : TL n δ) :
    tr (n + 1) δ (up n δ a * gen (n + 1) δ ⟨n - 1, by omega⟩) = tr n δ a := by
  rw [tr_comm δ (by omega), tr_eq, map_mul, mul_apply_eq_comp, act_gen, form_E δ (by omega),
    act_up_parallel, tr_eq]
  generalize TemperleyLieb.act n δ a (Finsupp.single (parallel n) 1) = x
  have fac : factor δ (n - 1) (parallel (n + 1)) = 1 :=
    ite_eq_right (by simp only [parallel_apply]; grind)
  rw [E_single, fac, mul_one, one_smul]
  suffices ((form δ (n + 1)).flip
      (Finsupp.single (cup (n - 1) (by omega) (parallel (n + 1))) 1)).comp
      (Finsupp.lmapDomain R R plus) = (form δ n).flip (Finsupp.single (parallel n) 1) from
    LinearMap.congr_fun this x
  apply ext_single; intro q
  simp [Finsupp.mapDomain_single, loops_plus_cup hn]

end form

/-! ### Step 4: the homomorphism -/

section crossing
variable {R M : Type*} [CommRing R] [Ring M] [Algebra R M] {a b δ : R}

/-- `A + A⁻¹ e` and `A⁻¹ + A e` are inverse to each other. -/
lemma crossing_inv (hab : a * b = 1) (hδ : δ = -a ^ 2 - b ^ 2) {x : M} (hx : x * x = δ • x) :
    (a • 1 + b • x) * (b • 1 + a • x) = 1 := by
  calc (a • 1 + b • x) * (b • 1 + a • x)
      = (a * b) • 1 + (a ^ 2) • x + (b ^ 2) • x + (a * b) • (x * x) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]; module
    _ = 1 := by rw [hx, hab, hδ]; module

/-- The product of three crossings. The coefficient of `x` is `A` as well. -/
lemma crossing_three (hab : a * b = 1) (hδ : δ = -a ^ 2 - b ^ 2) {x y : M} (hx : x * x = δ • x)
    (hxy : x * y * x = x) :
    (a • 1 + b • x) * (a • 1 + b • y) * (a • 1 + b • x) =
      (a ^ 3) • 1 + a • x + a • y + b • (x * y + y * x) := by
  have h1 : 2 * a ^ 2 * b + a * b ^ 2 * δ + b ^ 3 = a := by
    rw [hδ]; linear_combination (2 * a - a * (a * b + 1) - b ^ 3) * hab
  have h2 : a ^ 2 * b = a := by linear_combination a * hab
  have h3 : a * b ^ 2 = b := by linear_combination b * hab
  calc _ = (a ^ 3) • 1 + (2 * a ^ 2 * b) • x + (a * b ^ 2) • (x * x) + (b ^ 3) • (x * y * x) +
        (a ^ 2 * b) • y + (a * b ^ 2) • (x * y + y * x) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, smul_add]; module
    _ = (a ^ 3) • 1 + (2 * a ^ 2 * b + a * b ^ 2 * δ + b ^ 3) • x + (a ^ 2 * b) • y +
        (a * b ^ 2) • (x * y + y * x) := by rw [hx, hxy]; module
    _ = _ := by rw [h1, h2, h3]

lemma crossing_comm {x y : M} (h : x * y = y * x) :
    (a • 1 + b • x) * (a • 1 + b • y) = (a • 1 + b • y) * (a • 1 + b • x) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h]; module

end crossing

/-- The ring `ℤ[A, A⁻¹]`. The power `A^k` is `T k`. -/
abbrev Λ : Type := ℤ[T;T⁻¹]

/-- `δ = -A² - A⁻²`. -/
noncomputable def dl : Λ := -T 2 - T (-2)

lemma AA : (T 1 : Λ) * T (-1) = 1 := by rw [← T_add]; simp
lemma AA' : (T (-1) : Λ) * T 1 = 1 := by rw [← T_add]; simp
lemma dl_eq : dl = -(T 1 : Λ) ^ 2 - T (-1) ^ 2 := by rw [T_pow, T_pow]; rfl
lemma dl_eq' : dl = -(T (-1) : Λ) ^ 2 - T 1 ^ 2 := by rw [dl_eq]; ring

lemma dl_ne_zero : dl ≠ 0 := by
  intro h
  let ev : Λ →+* ℤ := eval₂ (RingHom.id ℤ) 1
  have := congrArg ev h
  simp [dl, ev] at this

/-- The image of a crossing, as an invertible element. -/
noncomputable def cross (i : Fin (n - 1)) : (TL n dl)ˣ where
  val := (T 1 : Λ) • 1 + (T (-1) : Λ) • gen n dl i
  inv := (T (-1) : Λ) • 1 + (T 1 : Λ) • gen n dl i
  val_inv := crossing_inv AA dl_eq (gen_sq dl i)
  inv_val := crossing_inv AA' dl_eq' (gen_sq dl i)

/-- Step 4. The homomorphism `θ` with `θ(σ_i) = A + A⁻¹ e_i`. -/
noncomputable def θ (n : ℕ) : Braid n →* (TL n dl)ˣ :=
  lift cross (fun i j h => Units.ext (crossing_comm (gen_far dl i j (.inl h))))
    (fun i j h => Units.ext (by
      change (_ • 1 + _ • gen n dl i) * (_ • 1 + _ • gen n dl j) * (_ • 1 + _ • gen n dl i) =
        (_ • 1 + _ • gen n dl j) * (_ • 1 + _ • gen n dl i) * (_ • 1 + _ • gen n dl j)
      rw [crossing_three AA dl_eq (gen_sq dl i) (gen_near dl i j (.inl h)),
        crossing_three AA dl_eq (gen_sq dl j) (gen_near dl j i (.inr h)),
        add_comm (gen n dl i * gen n dl j)]
      module))

lemma θ_σ (i : Fin (n - 1)) :
    (θ n (σ i) : TL n dl) = (T 1 : Λ) • 1 + (T (-1) : Λ) • gen n dl i := by
  rw [θ, lift_σ]; rfl

lemma θ_σ_inv (i : Fin (n - 1)) :
    (θ n (σ i)⁻¹ : TL n dl) = (T (-1) : Λ) • 1 + (T 1 : Λ) • gen n dl i := by
  rw [map_inv, θ, lift_σ]; rfl

lemma θ_mul (a b : Braid n) : (θ n (a * b) : TL n dl) = θ n a * θ n b := by rw [map_mul]; rfl

lemma θ_incl (b : Braid n) :
    (θ (n + 1) (Action.incl (Nat.le_succ n) b) : TL (n + 1) dl) = up n dl (θ n b) := by
  have : (θ (n + 1)).comp (Action.incl (Nat.le_succ n)) =
      (Units.map (up n dl).toRingHom.toMonoidHom).comp (θ n) := hom_ext fun i => by
    apply Units.ext
    change (θ (n + 1) (Action.incl (Nat.le_succ n) (σ i)) : TL (n + 1) dl) = up n dl (θ n (σ i))
    rw [Action.incl_σ, θ_σ, θ_σ, map_add, map_smul, map_smul, map_one, up_gen]
  exact congrArg Units.val (DFunLike.congr_fun this b)

/-! ### Step 5: the invariant -/

/-- The trace divided by `δ`: every `q ∪ q₀` has at least one closed curve. -/
noncomputable def trR (n : ℕ) : TL n dl →ₗ[Λ] Λ :=
  (Finsupp.linearCombination Λ fun q => dl ^ (loops q (parallel n) - 1)).comp (toPairing n dl)

lemma loops_pos (hn : 1 ≤ n) (q q' : Pairing n) : 1 ≤ loops q q' := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  exact pieces_pos

lemma dl_trR (hn : 1 ≤ n) (a : TL n dl) : dl * trR n a = tr n dl a := by
  suffices dl • trR n = tr n dl from LinearMap.congr_fun this a
  rw [trR, tr, ← LinearMap.smul_comp]
  congr 1
  apply ext_single; intro q
  simp only [LinearMap.smul_apply, Finsupp.linearCombination_single, one_mul, smul_eq_mul]
  rw [← pow_succ', Nat.sub_add_cancel (loops_pos hn q _)]

/-- The invertible element `-A³`. -/
noncomputable def cube : Λˣ :=
  ⟨-T 3, -T (-3), by rw [neg_mul_neg, ← T_add]; simp, by rw [neg_mul_neg, ← T_add]; simp⟩

/-- `J(β) = (-A³)^{-e(β)} δ⁻¹ tr(θ(β))`, an element of `ℤ[A, A⁻¹]`. -/
noncomputable def J (b : Braid n) : Λ := (cube ^ (-e b) : Λˣ) * trR n (θ n b)

lemma dl_J (hn : 1 ≤ n) (b : Braid n) :
    dl * J b = (cube ^ (-e b) : Λˣ) * tr n dl (θ n b) := by
  rw [J, mul_left_comm, dl_trR hn]

/-- Step 5. Invariance under conjugation. -/
theorem J_conj (hn : 1 ≤ n) (b g : Braid n) : J (g * b * g⁻¹) = J b := by
  apply mul_left_cancel₀ dl_ne_zero
  have he : e (g * b * g⁻¹) = e b := by rw [e_mul, e_mul, e_inv]; ring
  rw [dl_J hn, dl_J hn, he, θ_mul, tr_comm dl hn, ← θ_mul]
  congr 4; group

/-- Step 5. The two stabilizations. -/
theorem J_stab (hn : 1 ≤ n) (b : Braid n) :
    J (Action.incl (Nat.le_succ n) b * σ (n := n + 1) ⟨n - 1, by omega⟩) = J b ∧
      J (Action.incl (Nat.le_succ n) b * (σ (n := n + 1) ⟨n - 1, by omega⟩)⁻¹) = J b := by
  have t1 : (T 1 : Λ) * T 2 = T 3 := by rw [← T_add]; norm_num
  have t2 : (T 1 : Λ) * T (-2) = T (-1) := by rw [← T_add]; norm_num
  have t3 : (T (-1) : Λ) * T 2 = T 1 := by rw [← T_add]; norm_num
  have t4 : (T (-1) : Λ) * T (-2) = T (-3) := by rw [← T_add]; norm_num
  have c1 : (T 1 : Λ) * dl + T (-1) = (cube : Λ) := by
    change _ = -(T 3 : Λ); rw [dl]; linear_combination -t1 - t2
  have c2 : (T (-1) : Λ) * dl + T 1 = ((cube⁻¹ : Λˣ) : Λ) := by
    change _ = -(T (-3) : Λ); rw [dl]; linear_combination -t3 - t4
  constructor <;> apply mul_left_cancel₀ dl_ne_zero
  · rw [dl_J (by omega), dl_J hn, θ_mul, θ_σ, θ_incl, mul_add, mul_smul_comm, mul_smul_comm,
      mul_one, map_add, map_smul, map_smul, tr_up, tr_up_gen dl hn, e_mul, e_σ, Action.e_incl,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← add_mul, c1, ← mul_assoc, ← Units.val_mul,
      ← zpow_add_one]
    congr 3; ring
  · rw [dl_J (by omega), dl_J hn, θ_mul, θ_σ_inv, θ_incl, mul_add, mul_smul_comm, mul_smul_comm,
      mul_one, map_add, map_smul, map_smul, tr_up, tr_up_gen dl hn, e_mul, e_inv, e_σ,
      Action.e_incl, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← add_mul, c2, ← mul_assoc,
      ← Units.val_mul, ← zpow_sub_one]
    congr 3; ring

/-! ### Step 6: the closed diagram

A word with `m` letters is a map `w` on `Fin m`. The letter `(i, true)` is `σ_i` and `(i, false)` is
its inverse. The picture has the points `(k, j)`, where `k ≤ m` is the number of a vertical line and
`j` a position on it. The crossing with the number `k` lies between the lines `k` and `k+1`. A state
chooses at each crossing the `A`-smoothing (`true`) or the `B`-smoothing (`false`). -/

/-- The smoothed crossing. The `A`-smoothing of `σ_i` and the `B`-smoothing of its inverse respect
the directions: the strands go on in their positions (`none`). In the other two cases the two ends on
each side are joined with each other (`some i`). -/
def smooth (l : Fin (n - 1) × Bool) (a : Bool) : Option (Fin (n - 1)) :=
  if a = l.2 then none else some l.1

/-- The arcs between the vertical lines, if the crossings are smoothed as described by `t`. -/
inductive Arc {m : ℕ} (t : Fin m → Option (Fin (n - 1))) :
    Fin (m + 1) × Fin n → Fin (m + 1) × Fin n → Prop
  | level (k : Fin m) (j : Fin n) (h : ∀ i, t k = some i → j ≠ lo i ∧ j ≠ hi i) :
      Arc t (k.castSucc, j) (k.succ, j)
  | left (k : Fin m) (i) (h : t k = some i) : Arc t (k.castSucc, lo i) (k.castSucc, hi i)
  | right (k : Fin m) (i) (h : t k = some i) : Arc t (k.succ, lo i) (k.succ, hi i)

/-- The arcs of the smoothed closed diagram: the right end of each strand is joined to the left end
in the same position. -/
def Closed {m : ℕ} (t : Fin m → Option (Fin (n - 1))) (x y : Fin (m + 1) × Fin n) : Prop :=
  Arc t x y ∨ ∃ j, x = (Fin.last m, j) ∧ y = (0, j)

/-- The number of closed curves of the state `s`. -/
noncomputable def curves {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) (s : Fin m → Bool) : ℕ :=
  pieces (Closed fun k => smooth (w k) (s k))

/-- `a(s) - b(s)`. -/
def weight {m : ℕ} (s : Fin m → Bool) : ℤ := ∑ k, if s k then 1 else -1

/-- The bracket of the closed diagram, as the sum over all states. -/
noncomputable def bracket {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) : Λ :=
  ∑ s : Fin m → Bool, T (weight s) * dl ^ (curves w s - 1)

/-- The sum of the signs of the crossings. -/
def signs {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) : ℤ := ∑ k, if (w k).2 then 1 else -1

/-- The braid of a word. -/
def braid {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) : Braid n :=
  (List.ofFn fun k => if (w k).2 then σ (w k).1 else (σ (w k).1)⁻¹).prod

/-- The points of a pairing in the picture: the upper ones lie on the last line, and the lower ones
are the points of the first line in the opposite order. -/
def place (m : ℕ) (hn : 1 ≤ n) (x : ℕ) : Fin (m + 1) × Fin n :=
  if h : x < n then (Fin.last m, ⟨x, h⟩) else (0, ⟨(2 * n - 1 - x) % n, Nat.mod_lt _ hn⟩)

lemma place_up {m : ℕ} (hn : 1 ≤ n) {x : ℕ} (h : x < n) :
    place m hn x = (Fin.last m, ⟨x, h⟩) := dite_eq_left h

lemma place_low {m : ℕ} (hn : 1 ≤ n) {x : ℕ} (h : n ≤ x) (h' : x < 2 * n) :
    place m hn x = (0, ⟨2 * n - 1 - x, by omega⟩) := by
  rw [place, dite_eq_right (by omega)]
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt (by omega)))

/-- With the parallel pairing the ends are joined as in the closed diagram. -/
lemma closed_eq {m : ℕ} (hn : 1 ≤ n) (t : Fin m → Option (Fin (n - 1))) :
    pieces (Closed t) = pieces (Glue (Arc t) (place m hn) (parallel n)) := by
  have pl : ∀ j : Fin n, place m hn (parallel n j) = (0, j) := fun j => by
    have hj := j.2
    have e : parallel n j = 2 * n - 1 - j := by rw [parallel_apply, ite_eq_left (by omega)]
    rw [e, place_low hn (by omega) (by omega)]
    exact Prod.ext rfl (Fin.ext (by simp only; omega))
  refine pieces_eq id id ?_ ?_ (fun _ => rfl) (fun _ => rfl)
  · rintro a b (h | ⟨j, rfl, rfl⟩)
    · exact Quot.sound (.old h)
    · have := Quot.sound (r := Glue (Arc t) (place m hn) (parallel n)) (.arc j.val (by omega))
      rwa [pl, place_up hn j.2] at this
  · rintro a b (h | ⟨x, h⟩)
    · exact Quot.sound (.inl h)
    · by_cases hx : x < n
      · have := pl ⟨x, hx⟩
        simp only at this
        rw [id, id, this, place_up hn hx]
        exact Quot.sound (.inr ⟨_, rfl, rfl⟩)
      · have e : parallel n x = 2 * n - 1 - x := by rw [parallel_apply, ite_eq_left h]
        rw [id, id, e, place_low hn (by omega) h, place_up hn (by omega)]
        exact (Quot.sound (.inr ⟨_, rfl, rfl⟩)).symm

/-- Without crossings the picture consists of the curves of `q ∪ q₀`. -/
lemma empty_word (hn : 1 ≤ n) (t : Fin 0 → Option (Fin (n - 1))) (q : Pairing n) :
    pieces (Glue (Arc t) (place 0 hn) q) = loops q (parallel n) := by
  let f : Fin (0 + 1) × Fin n → Fin (2 * n) := fun x => ⟨x.2, by omega⟩
  have key : ∀ x (h : x < 2 * n), Quot.mk (Joined q (parallel n)) (f (place 0 hn x)) =
      Quot.mk _ ⟨x, h⟩ := by
    intro x h
    by_cases hx : x < n
    · rw [place_up hn hx]
    · rw [place_low hn (by omega) h]
      refine Quot.sound (.inr ?_)
      simp only [f, parallel_apply]; grind
  refine pieces_eq f (fun x => place 0 hn x) ?_ ?_ ?_ ?_
  · rintro a b (h | ⟨x, h⟩)
    · cases h with
      | level k => exact k.elim0
      | left k => exact k.elim0
      | right k => exact k.elim0
    · rw [key x h, key _ (q.lt h)]; exact Quot.sound (.inl rfl)
  · rintro a b (h | h)
    · have := Quot.sound (r := Glue (Arc t) (place 0 hn) q) (.arc a.val a.2)
      rwa [h] at this
    · rw [← h, parallel_apply, ite_eq_left a.2]
      refine congrArg _ ?_
      have ha := a.2
      by_cases hx : a.val < n
      · rw [place_up hn hx, place_low hn (by omega) (by omega)]
        exact Prod.ext rfl (Fin.ext (by simp only; omega))
      · rw [place_low hn (by omega) ha, place_up hn (by omega)]; rfl
  · rintro ⟨k, j⟩
    obtain rfl : k = 0 := Fin.ext (by omega)
    rw [show (f (0, j)).val = j.val from rfl, place_up hn j.2]; rfl
  · intro a; exact key a a.2

/-- The arcs of a longer word are the arcs of the shorter one and those at the last crossing. -/
lemma arc_castSucc {m : ℕ} {t : Fin (m + 1) → Option (Fin (n - 1))} {a b : Fin (m + 1) × Fin n}
    (h : Arc (fun k : Fin m => t k.castSucc) a b) :
    Arc t (a.1.castSucc, a.2) (b.1.castSucc, b.2) := by
  cases h with
  | level k j h => exact .level k.castSucc j h
  | left k i h => exact .left k.castSucc i h
  | right k i h => exact .right k.castSucc i h

/-- The induction over the arcs of a longer word. -/
lemma arc_cases {m : ℕ} {t : Fin (m + 1) → Option (Fin (n - 1))}
    {C : Fin (m + 2) × Fin n → Fin (m + 2) × Fin n → Prop}
    (old : ∀ a b, Arc (fun k : Fin m => t k.castSucc) a b →
      C (a.1.castSucc, a.2) (b.1.castSucc, b.2))
    (level : ∀ j, (∀ i, t (Fin.last m) = some i → j ≠ lo i ∧ j ≠ hi i) →
      C ((Fin.last m).castSucc, j) (Fin.last (m + 1), j))
    (left : ∀ i, t (Fin.last m) = some i →
      C ((Fin.last m).castSucc, lo i) ((Fin.last m).castSucc, hi i))
    (right : ∀ i, t (Fin.last m) = some i →
      C (Fin.last (m + 1), lo i) (Fin.last (m + 1), hi i))
    {a b} (h : Arc t a b) : C a b := by
  cases h with
  | level k j h =>
    induction k using Fin.lastCases with
    | last => exact level j h
    | cast k => exact old _ _ (.level k j h)
  | left k i h =>
    induction k using Fin.lastCases with
    | last => exact left i h
    | cast k => exact old _ _ (.left k i h)
  | right k i h =>
    induction k using Fin.lastCases with
    | last => exact right i h
    | cast k => exact old _ _ (.right k i h)

lemma place_low_cast {m : ℕ} (hn : 1 ≤ n) {x : ℕ} (h : ¬ x < n) :
    place (m + 1) hn x = ((place m hn x).1.castSucc, (place m hn x).2) := by
  rw [place, place, dite_eq_right h, dite_eq_right h]; rfl

/-- A last crossing that is smoothed along the directions can be left out. -/
lemma last_none {m : ℕ} (hn : 1 ≤ n) (t : Fin (m + 1) → Option (Fin (n - 1)))
    (ht : t (Fin.last m) = none) (q : Pairing n) :
    pieces (Glue (Arc t) (place (m + 1) hn) q) =
      pieces (Glue (Arc fun k : Fin m => t k.castSucc) (place m hn) q) := by
  let f : Fin (m + 2) × Fin n → Fin (m + 1) × Fin n := fun x =>
    (Fin.lastCases (motive := fun _ => Fin (m + 1)) (Fin.last m) (fun k => k) x.1, x.2)
  have f1 : ∀ k j, f (Fin.castSucc k, j) = (k, j) := fun k j => by simp [f]
  have f2 : ∀ j, f (Fin.last (m + 1), j) = (Fin.last m, j) := fun j => by simp [f]
  have fp : ∀ x, f (place (m + 1) hn x) = place m hn x := by
    intro x
    by_cases h : x < n
    · rw [place_up hn h, place_up hn h, f2]
    · rw [place_low_cast hn h, f1]
  have lev : ∀ j, Quot.mk (Glue (Arc t) (place (m + 1) hn) q) ((Fin.last m).castSucc, j) =
      Quot.mk _ (Fin.last (m + 1), j) := fun j =>
    Quot.sound (.old (.level (Fin.last m) j (by simp [ht])))
  have gp : ∀ x, Quot.mk (Glue (Arc t) (place (m + 1) hn) q)
      ((place m hn x).1.castSucc, (place m hn x).2) = Quot.mk _ (place (m + 1) hn x) := by
    intro x
    by_cases h : x < n
    · rw [place_up hn h, place_up hn h]; exact lev _
    · rw [place_low_cast hn h]
  refine pieces_eq f (fun x => (x.1.castSucc, x.2)) ?_ ?_ ?_ ?_
  · rintro a b (h | ⟨x, h⟩)
    · revert h
      refine arc_cases (C := fun a b => Quot.mk _ (f a) = Quot.mk _ (f b)) ?_ ?_ ?_ ?_
      · intro a b h; rw [f1, f1]; exact Quot.sound (.old h)
      · intro j _; rw [f1, f2]
      · intro i h; simp [ht] at h
      · intro i h; simp [ht] at h
    · rw [fp, fp]; exact Quot.sound (.arc x h)
  · rintro a b (h | ⟨x, h⟩)
    · exact Quot.sound (.old (arc_castSucc h))
    · rw [gp, gp]; exact Quot.sound (.arc x h)
  · rintro ⟨k, j⟩
    induction k using Fin.lastCases with
    | last => rw [f2]; exact lev j
    | cast k => rw [f1]
  · rintro ⟨k, j⟩; rw [f1]

/-- A last crossing that is smoothed in the other way is a layer in the sense of `Layer`. -/
lemma last_some {m : ℕ} (hn : 1 ≤ n) (t : Fin (m + 1) → Option (Fin (n - 1))) (i : Fin (n - 1))
    (ht : t (Fin.last m) = some i) (q : Pairing n) :
    pieces (Glue (Arc t) (place (m + 1) hn) q) =
      pieces (Layer (Arc fun k : Fin m => t k.castSucc) (place m hn) (· < n) q i.val) := by
  have hi' := i.2
  let f : Fin (m + 2) × Fin n → (Fin (m + 1) × Fin n) ⊕ {x // x < n} := fun x =>
    Fin.lastCases (motive := fun _ => (Fin (m + 1) × Fin n) ⊕ {x // x < n})
      (.inr ⟨x.2, x.2.2⟩) (fun k => .inl (k, x.2)) x.1
  let g : (Fin (m + 1) × Fin n) ⊕ {x // x < n} → Fin (m + 2) × Fin n :=
    Sum.elim (fun x => (x.1.castSucc, x.2)) (fun x => (Fin.last (m + 1), ⟨x, x.2⟩))
  have f1 : ∀ k j, f (Fin.castSucc k, j) = .inl (k, j) := fun k j => by simp [f]
  have f2 : ∀ j : Fin n, f (Fin.last (m + 1), j) = .inr ⟨j, j.2⟩ := fun j => by simp [f]
  have fg : ∀ a, f (g a) = a := by
    rintro (⟨k, j⟩ | x)
    · exact f1 k j
    · exact f2 ⟨x, x.2⟩
  have gf : ∀ a, g (f a) = a := by
    rintro ⟨k, j⟩
    induction k using Fin.lastCases with
    | last => rw [f2]; rfl
    | cast k => rw [f1]; rfl
  have new1 : ∀ x (h : x < n), new (place m hn) (· < n) x = .inr ⟨x, h⟩ := fun x h => dite_eq_left h
  have fp : ∀ x, f (place (m + 1) hn x) = new (place m hn) (· < n) x := by
    intro x
    by_cases h : x < n
    · rw [place_up hn h, f2, new1 x h]
    · rw [place_low_cast hn h, f1, new, dite_eq_right h]
  have gp : ∀ x, g (new (place m hn) (· < n) x) = place (m + 1) hn x := fun x => by rw [← fp, gf]
  have pj : ∀ j : Fin n, place m hn j = (Fin.last m, j) := fun j => place_up hn j.2
  have pj' : ∀ j : Fin n, place (m + 1) hn j = (Fin.last (m + 1), j) := fun j => place_up hn j.2
  have nj : ∀ j : Fin n, new (place m hn) (· < n) j = .inr ⟨j, j.2⟩ := fun j => new1 j j.2
  refine pieces_eq f g ?_ ?_ (fun a => by rw [gf]) (fun a => by rw [fg])
  · rintro a b (h | ⟨x, h⟩)
    · revert h
      refine arc_cases (C := fun a b => Quot.mk _ (f a) = Quot.mk _ (f b)) ?_ ?_ ?_ ?_
      · intro a b h; rw [f1, f1]; exact Quot.sound (.old h)
      · intro j h
        obtain ⟨h1, h2⟩ := h i ht
        rw [f1, f2, ← nj, ← pj]
        exact Quot.sound (.across j.val j.2 (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e)))
      · intro i' h
        obtain rfl : i = i' := Option.some.inj (ht.symm.trans h)
        rw [f1, f1, ← pj, ← pj]; exact Quot.sound .below
      · intro i' h
        obtain rfl : i = i' := Option.some.inj (ht.symm.trans h)
        rw [f2, f2, ← nj, ← nj]; exact Quot.sound .above
    · rw [fp, fp]; exact Quot.sound (.arc x h)
  · rintro a b (h | ⟨x, h⟩ | ⟨x, h, h1, h2⟩ | _ | _)
    · exact Quot.sound (.old (arc_castSucc h))
    · rw [gp, gp]; exact Quot.sound (.arc x h)
    · rw [gp]
      have := Quot.sound (r := Glue (Arc t) (place (m + 1) hn) q)
        (.old (.level (Fin.last m) ⟨x, h⟩ (fun i' h' => by
          obtain rfl : i = i' := Option.some.inj (ht.symm.trans h')
          exact ⟨fun e => h1 (congrArg Fin.val e), fun e => h2 (congrArg Fin.val e)⟩)))
      rw [place_up hn h, place_up hn h]; exact this
    · have e1 := pj (lo i); have e2 := pj (hi i)
      rw [lo_val] at e1; rw [hi_val] at e2
      rw [e1, e2]; exact Quot.sound (.old (.left (Fin.last m) i ht))
    · have e1 := pj' (lo i); have e2 := pj' (hi i)
      rw [lo_val] at e1; rw [hi_val] at e2
      rw [gp, gp, e1, e2]; exact Quot.sound (.old (.right (Fin.last m) i ht))

/-- The state sum, where the last line and the first line are joined by the pairing `q`. -/
noncomputable def stateSum (hn : 1 ≤ n) {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) (q : Pairing n) : Λ :=
  ∑ s : Fin m → Bool,
    T (weight s) * dl ^ pieces (Glue (Arc fun k => smooth (w k) (s k)) (place m hn) q)

/-- The image of a letter under `θ`. -/
lemma θ_letter (l : Fin (n - 1) × Bool) :
    (θ n (if l.2 then σ l.1 else (σ l.1)⁻¹) : TL n dl) =
      (T (if l.2 then 1 else -1) : Λ) • 1 + (T (if l.2 then -1 else 1) : Λ) • gen n dl l.1 := by
  obtain ⟨i, _ | _⟩ := l
  · exact θ_σ_inv i
  · exact θ_σ i

/-- Step 6. If `θ(β)` is multiplied out, each choice of a term at every crossing is a state. The
induction removes the last letter. -/
lemma form_state (hn : 1 ≤ n) {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) (q : Pairing n) :
    form dl n (TemperleyLieb.act n dl (θ n (braid w)) (Finsupp.single q 1))
      (Finsupp.single (parallel n) 1) = stateSum hn w q := by
  induction m generalizing q with
  | zero =>
    have : braid w = 1 := by simp [braid]
    rw [this, map_one, Units.val_one, map_one, one_apply_eq_self, form_single, stateSum,
      Fintype.sum_unique, empty_word]
    simp [weight]
  | succ m ih =>
    set l := w (Fin.last m) with hl
    have hi := l.1.2
    have split : braid w = braid (fun k : Fin m => w k.castSucc) *
        (if l.2 then σ l.1 else (σ l.1)⁻¹) := by
      rw [braid, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
    -- the left side
    rw [split, θ_mul, map_mul, mul_apply_eq_comp, θ_letter, map_add, map_smul, map_smul, map_one,
      act_gen, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
      E_single, one_mul, map_add, map_smul, map_smul, map_smul, map_add, LinearMap.add_apply,
      map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, ih, ih]
    -- the sum over the states is split at the last crossing
    have sum : stateSum hn w q = ∑ c : Bool, ∑ s : Fin m → Bool,
        T (weight (Fin.snoc s c : Fin (m + 1) → Bool)) * dl ^ pieces (Glue (Arc fun k =>
          smooth (w k) ((Fin.snoc s c : Fin (m + 1) → Bool) k)) (place (m + 1) hn) q) := by
      rw [stateSum, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 1) => Bool) _).symm
    have wt : ∀ (s : Fin m → Bool) c, weight (Fin.snoc s c : Fin (m + 1) → Bool) =
        weight s + if c then 1 else -1 := by
      intro s c; simp [weight, Fin.sum_univ_castSucc]
    have same : ∀ s : Fin m → Bool, pieces (Glue (Arc fun k =>
        smooth (w k) ((Fin.snoc s l.2 : Fin (m + 1) → Bool) k)) (place (m + 1) hn) q) =
        pieces (Glue (Arc fun k : Fin m => smooth (w k.castSucc) (s k)) (place m hn) q) := by
      intro s
      rw [last_none hn _ (by simp [smooth, ← hl])]
      simp only [Fin.snoc_castSucc]
    have other : ∀ s : Fin m → Bool, dl ^ pieces (Glue (Arc fun k =>
        smooth (w k) ((Fin.snoc s (!l.2) : Fin (m + 1) → Bool) k)) (place (m + 1) hn) q) =
        factor dl l.1.val q * dl ^ pieces (Glue (Arc fun k : Fin m => smooth (w k.castSucc) (s k))
          (place m hn) (cup l.1.val (by omega) q)) := by
      intro s
      rw [last_some hn _ l.1 (by simp [smooth, ← hl]), layer_pieces (by omega) (by omega) (by omega)]
      simp only [Fin.snoc_castSucc, factor]
      split_ifs <;> ring
    have two : ∀ F : Bool → Λ, ∑ c : Bool, F c = F l.2 + F (!l.2) := by
      intro F; rw [Fintype.sum_bool]; cases l.2 <;> simp [add_comm]
    rw [sum, two]
    simp only [same, other, wt, smul_eq_mul]
    congr 1
    · rw [stateSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [T_add]; ring
    · rw [stateSum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : (if (!l.2) = true then (1 : ℤ) else -1) = if l.2 = true then -1 else 1 := by
        cases l.2 <;> rfl
      rw [this, T_add]; ring

/-- Step 6. `δ⁻¹ tr(θ(β))` is the bracket of the closed diagram. -/
lemma bracket_eq (hn : 1 ≤ n) {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) :
    bracket w = trR n (θ n (braid w)) := by
  apply mul_left_cancel₀ dl_ne_zero
  rw [dl_trR hn, tr_eq, form_state hn, stateSum, bracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty (Fin (m + 1) × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  rw [mul_left_comm, ← pow_succ', curves, Nat.sub_add_cancel pieces_pos, closed_eq hn]

lemma signs_eq {m : ℕ} (w : Fin m → Fin (n - 1) × Bool) : signs w = e (braid w) := by
  induction m with
  | zero => simp [signs, braid]
  | succ m ih =>
    have split : braid w = braid (fun k : Fin m => w k.castSucc) *
        (if (w (Fin.last m)).2 then σ (w (Fin.last m)).1 else (σ (w (Fin.last m)).1)⁻¹) := by
      rw [braid, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
    rw [split, e_mul, ← ih, signs, Fin.sum_univ_castSucc, signs]
    congr 1
    split_ifs <;> simp

/-- Every braid is given by a word. -/
lemma braid_surjective (b : Braid n) : ∃ (m : ℕ) (w : Fin m → Fin (n - 1) × Bool), braid w = b := by
  suffices ∃ l : List (Fin (n - 1) × Bool), (l.map fun x => if x.2 then σ x.1 else (σ x.1)⁻¹).prod = b by
    obtain ⟨l, rfl⟩ := this
    refine ⟨l.length, l.get, ?_⟩
    rw [braid]
    congr 1
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  induction b using braid_induction with
  | one => exact ⟨[], rfl⟩
  | gen i => exact ⟨[(i, true)], by simp⟩
  | inv i => exact ⟨[(i, false)], by simp⟩
  | mul a b ha hb =>
    obtain ⟨l, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hb
    exact ⟨l ++ k, by simp⟩

/-- `grp.braids.jones.proof`. The generators `gen n δ i` and `σ i` have the numbers `i+1` in the
atom, `T k` is `A^k`, `dl` is `δ`, and `cube` is `-A³`. -/
theorem jones (n : ℕ) (hn : 1 ≤ n) :
    -- the definition of the trace
    (∀ a : TL n dl, tr n dl a = (TemperleyLieb.act n dl a (Finsupp.single (parallel n) 1)).sum
        fun q c => c * dl ^ loops q (parallel n)) ∧
    -- (a)
    (tr n dl 1 = dl ^ n ∧ (∀ a b : TL n dl, tr n dl (a * b) = tr n dl (b * a)) ∧
      (∀ a : TL n dl, tr (n + 1) dl (up n dl a) = dl * tr n dl a) ∧
      ∀ a : TL n dl, tr (n + 1) dl (up n dl a * gen (n + 1) dl ⟨n - 1, by omega⟩) = tr n dl a) ∧
    -- (b)
    (∀ i : Fin (n - 1), (θ n (σ i) : TL n dl) = (T 1 : Λ) • 1 + (T (-1) : Λ) • gen n dl i) ∧
    -- (c)
    ((∀ b : Braid n, dl * J b = (cube ^ (-e b) : Λˣ) * tr n dl (θ n b) ∧
        ∀ x : Λ, dl * x = (cube ^ (-e b) : Λˣ) * tr n dl (θ n b) → x = J b) ∧
      (∀ b g : Braid n, J (g * b * g⁻¹) = J b) ∧
      ∀ b : Braid n,
        J (Action.incl (Nat.le_succ n) b * σ (n := n + 1) ⟨n - 1, by omega⟩) = J b ∧
        J (Action.incl (Nat.le_succ n) b * (σ (n := n + 1) ⟨n - 1, by omega⟩)⁻¹) = J b) ∧
    -- (d)
    (∀ b : Braid n, ∃ (m : ℕ) (w : Fin m → Fin (n - 1) × Bool), braid w = b) ∧
    ∀ (m : ℕ) (w : Fin m → Fin (n - 1) × Bool), signs w = e (braid w) ∧
      J (braid w) = (cube ^ (-signs w) : Λˣ) * bracket w := by
  refine ⟨fun a => ?_, ⟨tr_one dl, tr_comm dl hn, tr_up dl, tr_up_gen dl hn⟩, θ_σ,
    ⟨fun b => ⟨dl_J hn b, fun x hx => mul_left_cancel₀ dl_ne_zero (hx.trans (dl_J hn b).symm)⟩,
      J_conj hn, J_stab hn⟩, braid_surjective, fun m w => ⟨signs_eq w, ?_⟩⟩
  · rw [tr, LinearMap.comp_apply, toPairing_apply, Finsupp.linearCombination_apply]; rfl
  · rw [J, bracket_eq hn, signs_eq]

end Arche.Lessons.Braids.Jones
