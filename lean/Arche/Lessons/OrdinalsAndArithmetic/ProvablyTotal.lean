import Mathlib.Computability.Ackermann
import Arche.Lessons.OrdinalsAndArithmetic.GoodsteinLength
import Arche.Lessons.OrdinalsAndArithmetic.Translation

/-!
# How fast a function can grow that arithmetic knows to be total

The rules and the removal of one cut are in `Derivations.lean`, the translation of proofs in `PA`
is in `Translation.lean`. Here the account is a number `k` and the bound is a function `F`.
-/

open Ordinal
open scoped Ordinal
noncomputable section
namespace Arche.Lessons.OrdinalsAndArithmetic.ProvablyTotal
open Arche.Lessons.OrdinalsAndArithmetic.Shared hiding F
open Arche.Lessons.OrdinalsAndArithmetic.Derivations
open Arche.Lessons.OrdinalsAndArithmetic.Translation
open Arche.Lessons.OrdinalsAndArithmetic.GoodsteinLength hiding P

/-! ### The norm of an ordinal, and the class of bounds -/

/-- The number of the powers of `ω` in the hereditary expression. -/
def norm : ONote → ℕ
  | .zero => 0
  | .oadd e n a => n * (1 + norm e) + norm a

def N (x : T) : ℕ := norm x.1

lemma coef_le_norm : ∀ x, coef x ≤ norm x
  | .zero => le_rfl
  | .oadd e n a => by
    have h1 := coef_le_norm e
    have h2 := coef_le_norm a
    have h3 : (n : ℕ) * 1 ≤ n * (1 + norm e) := Nat.mul_le_mul_left _ (by omega)
    have h4 : 1 * (1 + norm e) ≤ n * (1 + norm e) := Nat.mul_le_mul_right _ n.pos
    simp only [coef, norm, max_le_iff]; omega

lemma C_le_N (x : T) : C x ≤ N x := coef_le_norm x.1

lemma norm_add : ∀ x y : ONote, norm (x + y) ≤ norm x + norm y
  | .zero, y => by change norm y ≤ 0 + norm y; omega
  | .oadd e n a, y => by
    have ih := norm_add a y
    change norm (ONote.addAux e n (a + y)) ≤ _
    rcases hs : a + y with _ | ⟨f, m, d⟩
    · simp only [ONote.addAux, norm]; omega
    · rw [hs] at ih
      cases h : ONote.cmp e f
      · simp only [ONote.addAux, h, norm] at ih ⊢; omega
      · obtain rfl := ONote.eq_of_cmp_eq h
        simp only [ONote.addAux, h, norm, PNat.add_coe, add_mul] at ih ⊢; omega
      · simp only [ONote.addAux, h, norm] at ih ⊢; omega

lemma N_add (x y : T) : N (x + y) ≤ N x + N y := norm_add x.1 y.1

lemma N_pow (x : T) : N (pow x) = N x + 1 := by
  simp [N, pow, norm]; omega

lemma coef_add_le : ∀ x y : ONote, x.NF → y.NF → coef (x + y) ≤ coef x + coef y
  | .zero, y, _, _ => by change coef y ≤ 0 + coef y; omega
  | .oadd e n a, y, hx, hy => by
    have := hx.snd
    have ih := coef_add_le a y hx.snd hy
    change coef (ONote.addAux e n (a + y)) ≤ _
    rcases hs : a + y with _ | ⟨f, m, d⟩
    · simp only [ONote.addAux, coef]; omega
    · cases h : ONote.cmp e f
      · rw [hs] at ih; simp only [ONote.addAux, h, coef] at ih ⊢; omega
      · -- here `a` is absorbed by `y`
        obtain rfl := ONote.eq_of_cmp_eq h
        have r : (a + y).repr = a.repr + y.repr := ONote.repr_add a y
        have big : ω ^ e.repr ≤ a.repr + y.repr := by
          rw [← r, hs]; exact ONote.omega0_le_oadd e m d
        have ha := hx.snd'.repr_lt
        have hy' : ω ^ e.repr ≤ y.repr := by
          by_contra! l
          exact (isPrincipal_add_omega0_opow _ ha l).not_ge big
        rw [add_of_omega0_opow_le ha hy'] at r
        have nf := ONote.add_nf a y
        rw [ONote.repr_inj.1 r] at hs
        subst hs
        simp only [ONote.addAux, h, coef, PNat.add_coe]; omega
      · rw [hs] at ih; simp only [ONote.addAux, h, coef] at ih ⊢; omega

lemma C_add (x y : T) : C (x + y) ≤ C x + C y := coef_add_le x.1 y.1 x.2 y.2

/-- There are only finitely many ordinals with a bounded norm. -/
lemma norm_finite : ∀ m, {x : ONote | norm x ≤ m}.Finite
  | 0 => (Set.finite_singleton .zero).subset fun x hx => by
    cases x with
    | zero => rfl
    | oadd e n a =>
      have h4 : 1 * (1 + norm e) ≤ n * (1 + norm e) := Nat.mul_le_mul_right _ n.pos
      simp only [Set.mem_ofPred_eq, norm] at hx; omega
  | m + 1 => by
    have ih := norm_finite m
    have fn : {n : ℕ+ | (n : ℕ) ≤ m + 1}.Finite :=
      Set.Finite.of_finite_image ((Set.finite_Iic (m + 1)).subset (by rintro _ ⟨n, h, rfl⟩; exact h))
        (fun _ _ _ _ h => PNat.coe_injective h)
    refine ((ih.prod (fn.prod ih)).image (fun p => ONote.oadd p.1 p.2.1 p.2.2)).insert .zero
      |>.subset fun x hx => ?_
    cases x with
    | zero => exact .inl rfl
    | oadd e n a =>
      have h3 : (n : ℕ) * 1 ≤ n * (1 + norm e) := Nat.mul_le_mul_left _ (by omega)
      have h4 : 1 * (1 + norm e) ≤ n * (1 + norm e) := Nat.mul_le_mul_right _ n.pos
      have := n.pos
      simp only [Set.mem_ofPred_eq, norm] at hx
      refine .inr ⟨(e, n, a), ⟨?_, ?_, ?_⟩, rfl⟩ <;> simp only [Set.mem_ofPred_eq] <;> omega

lemma N_finite (m : ℕ) : {x : T | N x ≤ m}.Finite :=
  Set.Finite.of_finite_image ((norm_finite m).subset (by rintro _ ⟨x, h, rfl⟩; exact h))
    (fun _ _ _ _ h => Subtype.ext h)

/-- The class `𝓕` of bounds. -/
def Cls (F : ℕ → ℕ) : Prop := 1 ≤ F 0 ∧ ∀ x, F x + 2 ≤ F (x + 1)

variable {F G : ℕ → ℕ}

lemma Cls.two (h : Cls F) : ∀ x, 2 * x + 1 ≤ F x
  | 0 => h.1
  | x + 1 => by have := h.two x; have := h.2 x; omega

lemma Cls.gap (h : Cls F) {x y : ℕ} (l : x ≤ y) : F x + 2 * (y - x) ≤ F y := by
  induction y, l using Nat.le_induction with
  | base => simp
  | succ y _ ih => have := h.2 y; omega

lemma Cls.mono (h : Cls F) : Monotone F := fun x y l => by have := h.gap l; omega

lemma Cls.comp (hG : Cls G) (hF : Cls F) : Cls (G ∘ F) :=
  ⟨by have := hG.two (F 0); change 1 ≤ G (F 0); omega, fun x => by
    have := hG.gap (hF.mono (show x ≤ x + 1 by omega))
    have := hF.2 x
    change G (F x) + 2 ≤ G (F (x + 1)); omega⟩

/-! ### Step 1: derivations with a bound -/

/-- The account is a number, and the rule for `∀` replaces it by the maximum with `n`. -/
instance : Account ℕ where
  up := max
  up_mono n h := max_le_max_right n h
  le_up := le_max_left
  up_comm k m n := by omega
  up_idem k n := by omega

/-- The height has a norm at most `F(k)`, and the numbers named are at most `F(k)`. -/
def bd (F : ℕ → ℕ) (h : Cls F) : Ctl ℕ where
  hgt k α := ∃ x : T, x.repr = α ∧ N x ≤ F k
  num k n := n ≤ F k
  hgt_mono := fun l ⟨x, e, b⟩ => ⟨x, e, b.trans (h.mono l)⟩
  num_mono l b := b.trans (h.mono l)

/-- Step 1: the condition under which `F, k` may be replaced by `G, l`. -/
lemma weaker (hF : Cls F) (hG : Cls G) : Weaker (bd F hF) (bd G hG)
    fun k l => ∀ j, F (max k j) ≤ G (max l j) where
  up n h j := by
    change F (max (max _ n) j) ≤ G (max (max _ n) j)
    rw [max_assoc, max_assoc]; exact h _
  hgt h := fun ⟨x, e, b⟩ => ⟨x, e, b.trans (by simpa using h 0)⟩
  num h b := le_trans b (by simpa using h 0)

/-- Step 3: the inequalities for removing one cut. -/
lemma joins (hF : Cls F) (hG : Cls G) : Joins (bd F hF) (bd G hG) (bd (G ∘ F) (hG.comp hF))
    (fun k l => ∀ j, F (max k j) ≤ G (F (max l j)))
    (fun k l => ∀ j, G (max k j) ≤ G (F (max l j))) where
  add := by
    rintro k α β ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨y + x, NONote.repr_add y x, (N_add y x).trans ?_⟩
    have h1 := hF.two k
    have h2 := hG.gap (show k ≤ F k by omega)
    change N y + N x ≤ G (F k)
    omega
  num {k n} h := by
    have := hG.two (F k)
    change n ≤ F k at h; change n ≤ G (F k); omega
  left := weaker hF (hG.comp hF)
  left_refl k j := by have := hG.two (F (max k j)); omega
  right := weaker hG (hG.comp hF)
  right_refl k j := hG.mono (by have := hF.two (max k j); omega)
  back {k n} h j := by
    change n ≤ F k at h
    have h1 := hF.two (max k j)
    have h2 := hF.mono (le_max_left k j)
    refine hG.mono ?_
    change max (max k n) j ≤ _
    omega

/-! ### Step 4: removing all cuts of the highest rank -/

/-- `F_α(x)`: the greatest of `F(x) + 1` and all `F_γ(F_δ(x))` with `γ, δ < α` of norm at most
`F(x)`. -/
def hier (F : ℕ → ℕ) (α : T) (x : ℕ) : ℕ :=
  max (F x + 1) (((N_finite (F x)).toFinset ×ˢ (N_finite (F x)).toFinset).sup fun p =>
    if _h : p.1 < α ∧ p.2 < α then hier F p.1 (hier F p.2 x) else 0)
termination_by α
decreasing_by
  · exact _h.2
  · exact _h.1

lemma hier_ge (F : ℕ → ℕ) (α : T) (x : ℕ) : F x + 1 ≤ hier F α x := by
  rw [hier]; exact le_max_left _ _

lemma hier_pair {α γ δ : T} {x : ℕ} (h1 : γ < α) (h2 : δ < α) (n1 : N γ ≤ F x)
    (n2 : N δ ≤ F x) : hier F γ (hier F δ x) ≤ hier F α x := by
  conv_rhs => rw [hier]
  refine le_trans ?_ (le_max_right _ _)
  have := Finset.le_sup (f := fun p : T × T =>
    if _ : p.1 < α ∧ p.2 < α then hier F p.1 (hier F p.2 x) else 0)
    (b := (γ, δ)) (s := (N_finite (F x)).toFinset ×ˢ (N_finite (F x)).toFinset)
    (by simp [n1, n2])
  simpa [h1, h2] using this

lemma hier_le {α : T} {x M : ℕ} (h : F x + 1 ≤ M) (h' : ∀ γ < α, ∀ δ < α, N γ ≤ F x → N δ ≤ F x →
    hier F γ (hier F δ x) ≤ M) : hier F α x ≤ M := by
  rw [hier]
  refine max_le h (Finset.sup_le fun p hp => ?_)
  simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  split
  · rename_i q; exact h' _ q.1 _ q.2 hp.1 hp.2
  · exact Nat.zero_le _

lemma hier_cls (hF : Cls F) (α : T) : Cls (hier F α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine ⟨by have := hier_ge F α 0; omega, fun x => ?_⟩
    have big : 3 ≤ hier F α (x + 1) := by
      have := hier_ge F α (x + 1); have := hF.two (x + 1); omega
    suffices hier F α x ≤ hier F α (x + 1) - 2 by omega
    refine hier_le ?_ fun γ hγ δ hδ n1 n2 => ?_
    · have := hier_ge F α (x + 1); have := hF.2 x; omega
    · have l := hF.2 x
      have a := hier_pair (F := F) (x := x + 1) hγ hδ (by omega) (by omega)
      have b := (ih δ hδ).2 x
      have c := (ih γ hγ).gap (show hier F δ x ≤ hier F δ (x + 1) by omega)
      omega

lemma hier_mono (hF : Cls F) {α β : T} {x : ℕ} (h : β < α) (n : N β ≤ F x) :
    hier F β x ≤ hier F α x := by
  have p := (zero_le β).trans_lt h
  have := hier_pair (F := F) (x := x) h p n (Nat.zero_le _)
  refine ((hier_cls hF β).mono ?_).trans this
  have := hier_ge F 0 x
  have := hF.two x
  omega

/-- Step 4. -/
lemma eliminate (hF : Cls F) {r k : ℕ} {α : Ordinal.{0}} {Γ : Set Shared.F}
    (h : Der (bd F hF) (r + 1) k α Γ) : ∀ x : T, x.repr = α →
    Der (bd (hier F x) (hier_cls hF x)) r k (ω ^ α) Γ := by
  have pw : ∀ {a b : Ordinal.{0}}, a < b → ω ^ a < ω ^ b :=
    fun h => (opow_lt_opow_iff_right one_lt_omega0).2 h
  have H : ∀ {k : ℕ} {α : Ordinal.{0}} (x : T), x.repr = α → (bd F hF).hgt k α →
      (bd (hier F x) (hier_cls hF x)).hgt k (ω ^ α) := by
    rintro k α x rfl ⟨y, e, hy⟩
    obtain rfl := eq_of_repr e
    exact ⟨pow y, repr_pow y, by rw [N_pow]; have := hier_ge F y k; omega⟩
  -- the induction hypothesis for a premise, with the bound for the conclusion
  have step : ∀ {k' : ℕ} {α β : Ordinal.{0}} {Δ : Set Shared.F} (x : T), x.repr = α → β < α →
      (bd F hF).hgt k' β →
      (∀ y : T, y.repr = β → Der (bd (hier F y) (hier_cls hF y)) r k' (ω ^ β) Δ) →
      Der (bd (hier F x) (hier_cls hF x)) r k' (ω ^ β) Δ := by
    rintro k' α β Δ x rfl lt ⟨y, rfl, hy⟩ d
    have R : ∀ j, hier F y (max k' j) ≤ hier F x (max k' j) := fun j =>
      hier_mono hF lt (hy.trans (hF.mono (le_max_left _ _)))
    have d := d y rfl
    exact d.weaken (weaker _ _) R subset_rfl le_rfl le_rfl ((weaker _ _).hgt R d.hgt)
  induction h with
  | ax h hX v p => intro x e; exact .ax (H x e h) hX v p
  | and h hX v h1 h2 d1 d2 i1 i2 =>
    intro x e
    exact .and (H x e h) hX v (pw h1) (pw h2) (step x e h1 d1.hgt i1)
      (step x e h2 d2.hgt i2)
  | or₁ h hX v h1 d1 i1 =>
    intro x e; exact .or₁ (H x e h) hX v (pw h1) (step x e h1 d1.hgt i1)
  | or₂ h hX v h1 d1 i1 =>
    intro x e; exact .or₂ (H x e h) hX v (pw h1) (step x e h1 d1.hgt i1)
  | all b h hX v h1 d1 i1 =>
    intro x e
    exact .all _ (H x e h) hX v (fun n => pw (h1 n)) fun n =>
      step x e (h1 n) (d1 n).hgt (i1 n)
  | @ex k _ _ _ _ _ n h hX v hn h1 d1 i1 =>
    intro x e
    refine .ex n (H x e h) hX v ?_ (pw h1) (step x e h1 d1.hgt i1)
    have := hier_ge F x k
    change n ≤ F k at hn; change n ≤ hier F x k; omega
  | @cut k α β γ Γ C h hC h1 h2 d1 d2 i1 i2 =>
    intro x e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hC with hr | hr
    · exact .cut C (H x e h) hr (pw h1) (pw h2) (step x e h1 d1.hgt i1)
        (step x e h2 d2.hgt i2)
    · obtain ⟨y, ey, hy⟩ := d1.hgt
      obtain ⟨z, ez, hz⟩ := d2.hgt
      have ly : y < x := lt_repr.2 (by rw [ey, e]; exact h1)
      have lz : z < x := lt_repr.2 (by rw [ez, e]; exact h2)
      have q1 := i1 y ey
      have q2 := i2 z ez
      rcases positive_or C with pos | pos
      · exact (reduce (joins (hier_cls hF y) (hier_cls hF z)) hr.le pos q1 q2).weaken
          (weaker _ (hier_cls hF x))
          (fun j => hier_pair lz ly (hz.trans (hF.mono (le_max_left k j)))
            (hy.trans (hF.mono (le_max_left k j))))
          subset_rfl (sum_lt h2 h1).le le_rfl (H x e h)
      · exact (reduce (joins (hier_cls hF z) (hier_cls hF y)) (by rw [Shared.F.rank_neg]; exact hr.le)
          pos q2 (by rw [Shared.F.neg_neg]; exact q1)).weaken (weaker _ (hier_cls hF x))
          (fun j => hier_pair ly lz (hy.trans (hF.mono (le_max_left k j)))
            (hz.trans (hF.mono (le_max_left k j))))
          subset_rfl (sum_lt h1 h2).le le_rfl (H x e h)

/-! ### Step 5: from arithmetic to derivations with a bound -/

/-- The sentence `∀ x ∃ y g(x, y) = 0`. -/
def total (g : Sym 2) : Fm Empty 0 := .all (.ex (.eq (.app g x_) .zero))

/-- The ordinal `ω + m`. -/
lemma omega_add (m : ℕ) : ∃ x : T, x.repr = ω + (m : Ordinal) ∧ N x = 2 + m := by
  have nat : norm (ONote.ofNat m) = m := by
    cases m with
    | zero => rfl
    | succ m => simp [norm]
  have nf : (ONote.oadd 1 1 (ONote.ofNat m)).NF := by
    refine .oadd inferInstance 1 ?_
    rw [ONote.repr_one, Nat.cast_one]; exact ONote.nfBelow_ofNat m
  refine ⟨⟨_, nf⟩, ?_, ?_⟩
  · change ω ^ (ONote.repr 1) * ((1 : ℕ+) : ℕ) + (ONote.ofNat m).repr = _
    simp
  · have : norm 1 = 1 := rfl
    change 1 * (1 + norm 1) + norm (ONote.ofNat m) = _
    rw [nat, this]

lemma finite_N (h : ℕ) : ∃ x : T, x.repr = (h : Ordinal) ∧ N x = h := by
  refine ⟨NONote.ofNat h, ONote.repr_ofNat h, ?_⟩
  cases h with
  | zero => rfl
  | succ m => simp [N, NONote.ofNat, norm]

/-- The bound for the translation. -/
def base (m x : ℕ) : ℕ := ack m x + 2 * x + m + 2

lemma base_cls (m : ℕ) : Cls (base m) :=
  ⟨by unfold base; omega, fun x => by
    have := ack_mono_right m (Nat.le_succ x)
    unfold base; simp only [Nat.succ_eq_add_one] at this; omega⟩

lemma ack_primrec : ∀ m, Primrec (ack m)
  | 0 => Primrec.succ.of_eq fun n => (ack_zero n).symm
  | m + 1 => by
    have h : Primrec₂ fun _ y : ℕ => ack m y := (ack_primrec m).comp Primrec.snd
    refine (Primrec.nat_rec₁ (ack m 1) h).of_eq fun n => ?_
    induction n with
    | zero => exact (ack_succ_zero m).symm
    | succ n ih => rw [ack_succ_succ, ← ih]

lemma base_primrec (m : ℕ) : Primrec (base m) := by
  have h : Primrec fun x : ℕ => 2 * x := Primrec.nat_mul.comp (.const 2) .id
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (ack_primrec m) h) (.const m)) (.const 2)

lemma room (m : ℕ) : Room (bd (base m) (base_cls m)) m fun k x => x ≤ k where
  zero := Nat.zero_le
  le := le_trans
  up n h := h.trans (le_max_left _ n)
  self k n := le_max_right k n
  term {k ρ v} h h' := by
    have := h' k h
    change v ≤ ack m k + 2 * k + m + 2; omega
  num {k n} h := by change n ≤ ack m k + 2 * k + m + 2; omega
  fin {k n h} a b := by
    obtain ⟨x, e, hx⟩ := finite_N h
    exact ⟨x, e, by rw [hx]; unfold base; omega⟩
  omega {k h} a := by
    obtain ⟨x, e, hx⟩ := omega_add h
    exact ⟨x, e, by rw [hx]; unfold base; omega⟩

/-- `∃ y g(n, y) = 0` -/
def search (g : Sym 2) (n : ℕ) : Shared.F :=
  cl (snoc (fun _ => 0) n : Empty ⊕ Fin 1 → ℕ) (.ex (.eq (.app g x_) .zero))

/-- Step 5. -/
lemma bounded_start {g : Sym 2} (h : PA (total g)) :
    ∃ (F : ℕ → ℕ) (hF : Cls F) (m r : ℕ), Primrec F ∧
      ∀ n, Der (bd F hF) r n (ω + (m : Ordinal)) {search g n} := by
  obtain ⟨m, hm⟩ := translation h
  refine ⟨base m, base_cls m, m, m, base_primrec m, fun n => ?_⟩
  have d := hm ℕ _ _ (room m) 0
  rw [← cl_closed (fun _ => 0)] at d
  have := d.inv_all (view_all (fun _ => 0) (.ex (.eq (.app g x_) .zero))) n (Δ := ∅)
    (by rintro x rfl; exact .inl rfl)
  rw [show Account.up 0 n = n from Nat.zero_max n] at this
  exact this.mono le_rfl (by rintro x (rfl | h); exacts [rfl, h.elim]) le_rfl le_rfl this.hgt

/-! ### Step 6: reading off the example -/

lemma read (hF : Cls F) {k : ℕ} {α : Ordinal.{0}} {Γ : Set Shared.F}
    (h : Der (bd F hF) 0 k α Γ) {X : Shared.F} {Y : ℕ → Shared.F} {p : ℕ → Prop}
    (vX : X.view = .ex Y) (vY : ∀ y, (Y y).view = .lit (p y)) :
    (∀ Z ∈ Γ, Z = X ∨ ∃ y ≤ F k, Z = Y y) → ∃ y ≤ F k, p y := by
  induction h with
  | ax _ hX v q =>
    intro s
    rcases s _ hX with rfl | ⟨y, hy, rfl⟩
    · rw [vX] at v; cases v
    · rw [vY] at v; cases v; exact ⟨y, hy, q⟩
  | and _ hX v => intro s; rcases s _ hX with rfl | ⟨y, _, rfl⟩ <;> simp [vX, vY] at v
  | or₁ _ hX v => intro s; rcases s _ hX with rfl | ⟨y, _, rfl⟩ <;> simp [vX, vY] at v
  | or₂ _ hX v => intro s; rcases s _ hX with rfl | ⟨y, _, rfl⟩ <;> simp [vX, vY] at v
  | all _ _ hX v => intro s; rcases s _ hX with rfl | ⟨y, _, rfl⟩ <;> simp [vX, vY] at v
  | ex n _ hX v hn _ _ i1 =>
    intro s
    rcases s _ hX with rfl | ⟨y, _, rfl⟩
    · rw [vX] at v; cases v
      refine i1 ?_
      rintro Z (rfl | h)
      · exact .inr ⟨n, hn, rfl⟩
      · exact s Z h
    · rw [vY] at v; cases v
  | cut _ _ hC => exact absurd hC (Nat.not_lt_zero _)

/-- The functions `F^(i)` and the ordinals `α_i`. -/
def iter (F : ℕ → ℕ) (α : T) : ℕ → (ℕ → ℕ) × T
  | 0 => (F, α)
  | i + 1 => (hier (iter F α i).1 (iter F α i).2, pow (iter F α i).2)

lemma iter_cls (hF : Cls F) (α : T) : ∀ i, Cls (iter F α i).1
  | 0 => hF
  | i + 1 => hier_cls (iter_cls hF α i) _

/-- Step 6. -/
lemma example_bound {g : Sym 2} (hF : Cls F) {n r : ℕ} {α : T}
    (d : Der (bd F hF) r n α.repr {search g n}) :
    ∃ y ≤ (iter F α r).1 n, g.ev ![n, y] = 0 := by
  have all : ∀ i ≤ r, Der (bd (iter F α i).1 (iter_cls hF α i)) (r - i) n (iter F α i).2.repr
      {search g n} := by
    intro i
    induction i with
    | zero => exact fun _ => d
    | succ i ih =>
      intro h
      have q := ih (by omega)
      rw [show r - i = r - (i + 1) + 1 by omega] at q
      have := eliminate _ q _ rfl
      change Der _ _ _ (pow (iter F α i).2).repr _
      rw [repr_pow]; exact this
  have q := all r le_rfl
  rw [Nat.sub_self] at q
  obtain ⟨y, hy, e⟩ := read _ q (view_ex ..) (fun y => view_eq ..)
    (by rintro Z rfl; exact .inl rfl)
  refine ⟨y, hy, ?_⟩
  change g.ev _ = 0 at e
  refine Eq.trans (congrArg g.ev ?_) e
  funext i
  fin_cases i <;> rfl

/-! ### Step 7: primitive recursive functions are bounded by `E` -/

/-- `ω ^ θ · c` -/
def pm (θ : T) : ℕ → T
  | 0 => 0
  | c + 1 => ⟨.oadd θ.1 c.succPNat 0, .oadd θ.2 _ .zero⟩

lemma repr_pm (θ : T) : ∀ c, (pm θ c).repr = ω ^ θ.repr * (c : Ordinal)
  | 0 => by rw [Nat.cast_zero, mul_zero]; rfl
  | c + 1 => by
    change ω ^ θ.1.repr * ((c.succPNat : ℕ) : Ordinal) + 0 = _
    rw [add_zero, Nat.succPNat_coe]; rfl

lemma C_pm (θ : T) (c : ℕ) : C (pm θ c) ≤ max c (C θ) := by
  cases c with
  | zero => exact Nat.zero_le _
  | succ c =>
    simp only [C, pm, coef, Nat.succPNat_coe]
    omega

lemma pm_lt {θ η : T} (h : θ < η) (c : ℕ) {d : ℕ} (hd : 0 < d) : pm θ c < pm η d := by
  rw [lt_repr, repr_pm, repr_pm]
  have h1 : ω ^ θ.repr * (c : Ordinal) < ω ^ η.repr := by
    have := opow_mul_add_lt_opow (natCast_lt_omega0 c) (opow_pos θ.repr omega0_pos) (lt_repr.1 h)
    rwa [add_zero] at this
  refine h1.trans_le ?_
  simpa using mul_le_mul_right (show (1 : Ordinal) ≤ d by exact_mod_cast hd) (ω ^ η.repr)

lemma pm_le (θ : T) {c d : ℕ} (h : c ≤ d) : pm θ c ≤ pm θ d := by
  rw [le_repr, repr_pm, repr_pm]
  exact mul_le_mul_right (by exact_mod_cast h) _

/-- Part (d) of the theorem on `E`, for multiples of one power of `ω`. -/
lemma E_pm (θ : T) (c d b : ℕ) (h : c + d ≤ b) (h' : C θ ≤ b) :
    E (pm θ c) (E (pm θ d) b) ≤ E (pm θ (c + d)) b := by
  have e : pm θ (c + d) = pm θ c + pm θ d := eq_of_repr (by
    rw [NONote.repr_add, repr_pm, repr_pm, repr_pm, Nat.cast_add, mul_add])
  rw [e]
  refine E_add_below _ b ?_ ?_
  · intro f hf
    cases c with
    | zero => simp [pm, exps] at hf
    | succ c =>
      simp only [pm, exps, List.mem_singleton] at hf
      subst hf
      have : (pm θ d).repr < ω ^ Order.succ θ.repr := by
        rw [repr_pm]
        have := opow_mul_add_lt_opow (natCast_lt_omega0 d) (opow_pos θ.repr omega0_pos)
          (Order.lt_succ θ.repr)
        rwa [add_zero] at this
      exact this
  · rw [← e]; exact (C_pm θ _).trans (by omega)

lemma E_iterate (θ : T) : ∀ x b, x ≤ b → C θ ≤ b → (E (pm θ 1))^[x] b ≤ E (pm θ x) b
  | 0, b, _, _ => by rw [show pm θ 0 = 0 from rfl, E_zero]; rfl
  | x + 1, b, h, h' => by
    rw [Function.iterate_succ_apply]
    have := le_E (pm θ 1) b
    exact (E_iterate θ x _ (by omega) (by omega)).trans (E_pm θ x 1 b h h')

/-- The finite ordinal `m`. -/
def fin (m : ℕ) : T := NONote.ofNat m
lemma repr_fin (m : ℕ) : (fin m).repr = m := ONote.repr_ofNat m
lemma C_fin (m : ℕ) : C (fin m) = m := by
  cases m with
  | zero => rfl
  | succ m => simp [C, fin, NONote.ofNat, coef]
lemma fin_lt (m : ℕ) : fin m < fin (m + 1) := by
  rw [lt_repr, repr_fin, repr_fin]; exact_mod_cast Nat.lt_succ_self m

/-- `A(m, x) ≤ E(ω^{m+1}, x)` for large `x`. -/
lemma ack_le_E : ∀ m, ∃ x₀, ∀ x ≥ x₀, ack m x ≤ E (pm (fin (m + 1)) 1) x
  | 0 => ⟨0, fun x _ => by
    rw [ack_zero]
    have := E_drop (β := 0) (α := pm (fin (0 + 1)) 1) (b := x) (by
      rw [lt_repr, repr_pm, repr_zero, Nat.cast_one, mul_one]; exact opow_pos _ omega0_pos)
      (Nat.zero_le _)
    rwa [E_zero] at this⟩
  | m + 1 => by
    obtain ⟨x₀, h⟩ := ack_le_E m
    refine ⟨max x₀ (max (m + 2) (ack m 1)), fun x hx => ?_⟩
    -- `A(m+1, x)` applies `A(m, ·)` `x` times to `A(m, 1) ≤ x + 1`
    have it : ∀ x, ack (m + 1) x = (ack m)^[x] (ack m 1) := by
      intro x
      induction x with
      | zero => rw [ack_succ_zero]; rfl
      | succ x ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply']
    have s1 : (ack m)^[x] (ack m 1) ≤ (ack m)^[x] (x + 1) :=
      (ack_mono_right m).iterate x (by omega)
    have s2 : ∀ j b, x₀ ≤ b → (ack m)^[j] b ≤ (E (pm (fin (m + 1)) 1))^[j] b := by
      intro j
      induction j with
      | zero => exact fun _ _ => le_rfl
      | succ j ih =>
        intro b hb
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ((ack_mono_right m).iterate j (h b hb)).trans
          (ih _ (hb.trans (le_E _ b)))
    have c := C_fin (m + 1)
    have s3 := E_iterate (fin (m + 1)) x (x + 1) (by omega) (by omega)
    have s4 := E_drop (pm_lt (fin_lt (m + 1)) x (d := 1) one_pos) (b := x)
      ((C_pm _ _).trans (by omega))
    rw [it]
    exact s1.trans ((s2 x _ (by omega)).trans (s3.trans s4))

/-- Step 7. -/
lemma primrec_le_E {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ (δ : T) (x₀ : ℕ), ∀ x ≥ x₀, f x ≤ E (pm δ 1) x := by
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.1 hf)
  obtain ⟨x₀, h⟩ := ack_le_E m
  exact ⟨_, x₀, fun x hx => (hm x).le.trans (h x hx)⟩

/-! ### Steps 8 and 9 -/

lemma lt_add_left {δ μ α : T} (h : μ < α) : δ + μ < δ + α := by
  rw [lt_repr, NONote.repr_add, NONote.repr_add]; exact (add_lt_add_iff_left _).2 h

/-- Step 8: the new bounds are bounded by `E`. -/
lemma hier_le_E (hF : Cls F) {δ : T} {x₀ : ℕ}
    (H : ∀ x ≥ x₀, F x + x + C δ + 4 ≤ E (pm δ 1) x) (α : T) :
    ∀ x ≥ x₀ + C δ + N α + 2, hier F α x ≤ E (pm (δ + α) 2) x := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x hx
    have hxH := H x (by omega)
    have cα := C_le_N α
    have cδα := C_add δ α
    have dle : δ ≤ δ + α := by rw [le_repr, NONote.repr_add]; exact le_self_add
    have mon : ∀ {θ η : T}, θ ≤ η → pm θ 1 ≤ pm η 1 := fun {θ η} h => by
      rcases h.lt_or_eq with h | rfl
      · exact (pm_lt h 1 one_pos).le
      · exact le_rfl
    refine hier_le ?_ fun γ hγ η hη n1 n2 => ?_
    · have := E_mono ((mon dle).trans (pm_le _ (show 1 ≤ 2 by omega))) x
      omega
    obtain ⟨μ, hμ, nμ, lγ, lη⟩ : ∃ μ < α, N μ ≤ F x ∧ γ ≤ μ ∧ η ≤ μ := by
      rcases le_total γ η with l | l
      · exact ⟨η, hη, n2, l, le_rfl⟩
      · exact ⟨γ, hγ, n1, le_rfl, l⟩
    let y := E (pm (δ + α) 1) x
    have hy : F x + x + C δ + 4 ≤ y := hxH.trans (E_mono (mon dle) x)
    have up : ∀ ξ ≤ μ, N ξ ≤ F x → ∀ z ≥ x, hier F ξ z ≤ hier F μ z := by
      intro ξ hξ nξ z hz
      rcases hξ.lt_or_eq with l | rfl
      · exact hier_mono hF l (nξ.trans (hF.mono hz))
      · exact le_rfl
    have mμ := (hier_cls hF μ).mono
    have geμ : ∀ z, z ≤ hier F μ z := fun z => by
      have := (hier_cls hF μ).two z; omega
    have s1 : hier F γ (hier F η x) ≤ hier F μ (hier F μ y) := by
      have a : hier F η x ≤ hier F μ y := (up η lη n2 x le_rfl).trans (mμ (by omega))
      have b : x ≤ hier F μ y := (show x ≤ y by omega).trans (geμ y)
      exact ((hier_cls hF γ).mono a).trans (up γ lγ n1 _ b)
    have b1 := ih μ hμ y (by omega)
    have b2 := ih μ hμ (hier F μ y) (by have := geμ y; omega)
    have b3 := (E_strictMono (pm (δ + μ) 2)).monotone b1
    have cμ := C_le_N μ
    have cδμ := C_add δ μ
    have b4 := E_pm (δ + μ) 2 2 y (by omega) (by omega)
    have b5 := E_mono (pm_lt (lt_add_left (δ := δ) hμ) 4 (d := 1) one_pos).le y
    have b6 := E_pm (δ + α) 1 1 x (by omega) (by omega)
    exact s1.trans (b2.trans (b3.trans (b4.trans (b5.trans b6))))

/-- Step 9: all functions `F^(i)` are bounded by functions `E`. -/
lemma iter_le_E (hF : Cls F) (pF : Primrec F) (α : T) : ∀ i, ∃ (δ : T) (x₀ : ℕ), ∀ x ≥ x₀,
    (iter F α i).1 x + x + C δ + 4 ≤ E (pm δ 1) x
  | 0 => by
    obtain ⟨δ, x₀, h⟩ := primrec_le_E (f := fun x => F x + 2 * x)
      (Primrec.nat_add.comp pF (Primrec.nat_mul.comp (.const 2) .id))
    refine ⟨δ, max x₀ (C δ + 4), fun x hx => ?_⟩
    have := h x (by omega)
    change F x + x + C δ + 4 ≤ _
    omega
  | i + 1 => by
    obtain ⟨δ, x₀, h⟩ := iter_le_E hF pF α i
    have cl := iter_cls hF α i
    set G := (iter F α i).1
    set ξ := (iter F α i).2
    let θ := δ + ξ
    have e1 : (θ + fin 1).repr = θ.repr + 1 := by rw [NONote.repr_add, repr_fin, Nat.cast_one]
    have lθ : θ < θ + fin 1 := by rw [lt_repr, e1]; exact lt_add_one _
    refine ⟨θ + fin 1, x₀ + C δ + N ξ + C θ + C (θ + fin 1) + 6, fun x hx => ?_⟩
    have s8 := hier_le_E cl h ξ x (by omega)
    let B := E (pm θ 2)
    have dle : pm δ 1 ≤ pm θ 2 := by
      have : δ ≤ θ := by rw [le_repr, NONote.repr_add]; exact le_self_add
      rcases this.lt_or_eq with l | l
      · exact (pm_lt l 1 two_pos).le
      · rw [← l]; exact pm_le _ (by omega)
    have b1 : G x + x ≤ B x := by
      have := h x (by omega); have := E_mono dle x; change _ ≤ E (pm θ 2) x; omega
    have b2 := cl.two x
    -- `B(B(x)) ≥ B(x) + (B(x) - x)`
    have gap : ∀ d x, B x + d ≤ B (x + d) := by
      intro d x
      induction d with
      | zero => exact le_rfl
      | succ d ih => have := E_lt_succ (pm θ 2) (x + d); change B (x + d) < B (x + (d + 1)) at this; omega
    have b3 := gap (B x - x) x
    rw [show x + (B x - x) = B x by omega] at b3
    have b4 : B (B x) ≤ E (pm θ 4) x := E_pm θ 2 2 x (by omega) (by omega)
    have b5 := E_mono (pm_lt lθ 4 (d := 1) one_pos).le x
    change hier G ξ x + x + C (θ + fin 1) + 4 ≤ _
    change hier G ξ x ≤ B x at s8
    omega

/-- `logic.proof-theory.provably-total.proof`. -/
theorem provablyTotal (g : Sym 2) (h : PA (.all (.ex (.eq (.app g x_) .zero)))) :
    ∃ (β : T) (n₀ : ℕ), ∀ n ≥ n₀, ∃ y ≤ E β n, g.ev ![n, y] = 0 := by
  obtain ⟨F, hF, m, r, pF, d⟩ := bounded_start h
  obtain ⟨α, hα, _⟩ := omega_add m
  obtain ⟨δ, x₀, b⟩ := iter_le_E hF pF α r
  refine ⟨pm δ 1, x₀, fun n hn => ?_⟩
  obtain ⟨y, hy, e⟩ := example_bound hF (α := α) (by rw [hα]; exact d n)
  exact ⟨y, by have := b n hn; omega, e⟩

end Arche.Lessons.OrdinalsAndArithmetic.ProvablyTotal
