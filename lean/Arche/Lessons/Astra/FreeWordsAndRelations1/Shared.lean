import Mathlib

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {m n : ℕ} [NeZero m] [NeZero n] {t : ℤ} {G H : Type*} [Group G] [Group H]
  {a b : G} {c d : H}

structure Rel (m n : ℕ) (t : ℤ) (a b : G) : Prop where
  left : a ^ m = 1
  right : b ^ n = 1
  act : b * a * b⁻¹ = a ^ t

def form (a b : G) (z : Fin m × Fin n) : G := a ^ z.1.val * b ^ z.2.val

def red (m : ℕ) [NeZero m] (i : ℤ) : Fin m := ⟨(i : ZMod m).val, ZMod.val_lt _⟩

lemma reduce (ha : a ^ m = 1) (i : ℤ) : a ^ (red m i).val = a ^ i := by
  rw [← zpow_natCast, show ((red m i).val : ℤ) = i % m from ZMod.val_intCast i,
    ← zpow_eq_zpow_emod' i ha]

omit [NeZero m] [NeZero n] in
lemma conjugate (r : Rel m n t a b) (j : ℕ) : b ^ j * a * (b ^ j)⁻¹ = a ^ (t ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' b, show b * b ^ j * a * (b * b ^ j)⁻¹ =
        b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ by group, ih, ← conj_zpow, r.act, ← zpow_mul, pow_succ' t]

omit [NeZero m] [NeZero n] in
lemma rule (r : Rel m n t a b) (i k : ℤ) (j l : ℕ) :
    a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ (i + t ^ j * k) * b ^ (j+l) := by
  rw [zpow_add, zpow_mul, ← conjugate r j, conj_zpow, pow_add]
  group

def combine (t : ℤ) (x y : Fin m × Fin n) : Fin m × Fin n :=
  (red m (x.1.val + t ^ x.2.val * (y.1.val : ℤ)),red n (x.2.val + (y.2.val : ℤ)))

lemma product (r : Rel m n t a b) (x y : Fin m × Fin n) :
    form a b (combine t x y) = form a b x * form a b y := by
  simp only [form,combine,reduce r.left,reduce r.right,zpow_add b,zpow_natCast]
  simpa only [zpow_natCast,pow_add] using
    (rule r x.1.val y.1.val x.2.val y.2.val).symm

lemma letters (r : Rel m n t a b) :
    form a b (red m 1,red n 0) = a ∧ form a b (red m 0,red n 1) = b := by
  simp [form,reduce r.left,reduce r.right]

lemma collect (r : Rel m n t a b) (g : G) (hg : g ∈ closure {a,b}) :
    ∃ z : Fin m × Fin n, form a b z = g := by
  have move (u : G) (hu : u ∈ ({a,b} : Set G)) (k : ℤ) (y : G)
      (hy : ∃ z : Fin m × Fin n, form a b z = y) :
      ∃ z : Fin m × Fin n, form a b z = u ^ k * y := by
    obtain ⟨z,rfl⟩ := hy
    suffices ∃ v : Fin m × Fin n, form a b v = u ^ k by
      obtain ⟨v,hv⟩ := this
      exact ⟨combine t v z, by rw [product r,hv]⟩
    rcases hu with rfl | hu
    · exact ⟨(red m k,red n 0),by simp [form,reduce r.left,reduce r.right]⟩
    · obtain rfl : u = b := hu
      exact ⟨(red m 0,red n k),by simp [form,reduce r.left,reduce r.right]⟩
  induction hg using closure_induction_left with
  | one => exact ⟨(red m 0,red n 0),by simp [form,reduce r.left,reduce r.right]⟩
  | mul_left u hu y _ hy => simpa using move u hu 1 y hy
  | inv_mul_cancel u hu y _ hy => simpa using move u hu (-1) y hy

def Fits (m n : ℕ) (t : ℤ) (a b : G) :=
  Rel m n t a b ∧ closure {a,b} = ⊤ ∧ Nat.card G = m*n

theorem iff_forms (r : Rel m n t a b) :
    Fits m n t a b ↔ Function.Bijective (form (m := m) (n := n) a b) := by
  rw [Nat.bijective_iff_surjective_and_card, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  constructor
  · exact fun ⟨_,gen,card⟩ => ⟨fun g => collect r g (by rw [gen]; trivial),card.symm⟩
  · rintro ⟨sur,card⟩
    refine ⟨r,(eq_top_iff' _).mpr ?_,card.symm⟩
    intro g
    obtain ⟨z,rfl⟩ := sur g
    exact mul_mem (pow_mem (subset_closure (by simp : a ∈ ({a,b} : Set G))) _)
      (pow_mem (subset_closure (by simp : b ∈ ({a,b} : Set G))) _)

lemma order {x : G} (h : x ^ m = 1) (inj : Function.Injective (fun i : Fin m => x ^ i.val)) :
    orderOf x = m := by
  have pos := NeZero.pos m
  refine le_antisymm (orderOf_le_of_pow_eq_one pos h) (le_of_not_gt fun lt => ?_)
  have eq := inj (a₁ := ⟨orderOf x,lt⟩) (a₂ := ⟨0,pos⟩)
    ((pow_orderOf_eq_one x).trans (pow_zero x).symm)
  exact (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,h⟩)).ne'
    (congrArg Fin.val eq)

def Model (m n : ℕ) (t : ℤ) (a b : G) [NeZero m] [NeZero n] :=
  Fits m n t a b ∧ orderOf a = m ∧ orderOf b = n ∧
  (∀ g : G, ∃! z : Fin m × Fin n, form a b z = g) ∧
  (∀ x y : Fin m × Fin n, form a b x * form a b y = form a b (combine t x y)) ∧
  (∀ (i k : ℤ) (j l : ℕ), a ^ i * b ^ j * (a ^ k * b ^ l) =
    a ^ (i + t ^ j * k) * b ^ (j+l))

theorem model (h : Fits m n t a b) : Model m n t a b := by
  have bij := (iff_forms h.1).mp h
  refine ⟨h,order h.1.left ?_,order h.1.right ?_,?_,fun x y => (product h.1 x y).symm,rule h.1⟩
  · intro i j e
    exact congrArg Prod.fst (bij.1 (a₁ := (i,red n 0)) (a₂ := (j,red n 0))
      (congrArg (· * b ^ (red n 0).val) e))
  · intro i j e
    exact congrArg Prod.snd (bij.1 (a₁ := (red m 0,i)) (a₂ := (red m 0,j))
      (congrArg (a ^ (red m 0).val * ·) e))
  · intro g
    obtain ⟨z,hz⟩ := bij.2 g
    exact ⟨z,hz,fun w hw => bij.1 (hw.trans hz.symm)⟩

theorem necessary (h : Fits m n t a b) : t ^ n ≡ 1 [ZMOD (m : ℤ)] := by
  have e := conjugate h.1 n
  rw [h.1.right, one_mul, inv_one, mul_one] at e
  have z : a ^ (t ^ n) = a ^ (1 : ℤ) := e.symm.trans (zpow_one a).symm
  have f := zpow_eq_zpow_iff_modEq.mp z
  rwa [(model h).2.1] at f

theorem universal (h : Fits m n t a b) (s : Rel m n t c d) :
    ∃! f : G →* H, f a = c ∧ f b = d := by
  let e := Equiv.ofBijective _ ((iff_forms h.1).mp h)
  let f : G → H := fun g => form c d (e.symm g)
  have value (x : Fin m × Fin n) : f (form a b x) = form c d x := by
    change form c d (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have mul (x y : G) : f (x*y) = f x * f y := by
    obtain ⟨i,rfl⟩ := ((iff_forms h.1).mp h).2 x
    obtain ⟨j,rfl⟩ := ((iff_forms h.1).mp h).2 y
    rw [← product h.1,value,value,value,product s]
  let F : G →* H := MonoidHom.mk' f mul
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · change f a = c
    exact (congrArg f (letters h.1).1.symm).trans ((value _).trans (letters s).1)
  · change f b = d
    exact (congrArg f (letters h.1).2.symm).trans ((value _).trans (letters s).2)
  · rintro k ⟨ka,kb⟩
    ext x
    obtain ⟨z,rfl⟩ := ((iff_forms h.1).mp h).2 x
    change k (form a b z) = f (form a b z)
    rw [value]
    simp [form,ka,kb]

theorem unique (h : Fits m n t a b) (s : Fits m n t c d) :
    ∃ e : G ≃* H, e a = c ∧ e b = d := by
  obtain ⟨f,⟨fa,fb⟩,_⟩ := universal h s.1
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := ((iff_forms s.1).mp s).2 x
    exact ⟨form a b z, by simp [form,fa,fb]⟩
  have : Finite G := Finite.of_surjective _ ((iff_forms h.1).mp h).2
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨sur,h.2.2.trans s.2.2.symm⟩),fa,fb⟩

end Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
