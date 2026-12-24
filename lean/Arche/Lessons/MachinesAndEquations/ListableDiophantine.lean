import Arche.Lessons.MachinesAndEquations.RegisterMachine
import Arche.Lessons.MachinesAndEquations.Conditions

/-! Listable sets are Diophantine, and no algorithm solves polynomial equations. -/
namespace Arche.Lessons.MachinesAndEquations.ListableDiophantine
open Shared Digits Conditions Dioph Sum Undecidable.Listable
open scoped Dioph

/-! ### Step 4: the six conditions are Diophantine -/
section
variable {α : Type}

lemma true_dioph : Dioph (Set.univ : Set (α → ℕ)) :=
  Dioph.ext (D.0 D= D.0) fun _ => by simp

lemma all_dioph {S : ℕ → Set (α → ℕ)} (n : ℕ) (h : ∀ i < n, Dioph (S i)) :
    Dioph {v | ∀ i < n, v ∈ S i} := by
  induction n with
  | zero => exact Dioph.ext true_dioph fun _ => by simp
  | succ n ih =>
    refine Dioph.ext ((ih fun i hi => h i (by omega)) D∧ h n (by omega)) fun v => ?_
    constructor
    · rintro ⟨a, b⟩ i hi
      obtain h | rfl : i < n ∨ i = n := by omega
      exacts [a i h, b]
    · exact fun a => ⟨fun i hi => a i (by omega), a n (by omega)⟩

lemma sum_dioph {f : ℕ → (α → ℕ) → ℕ} (n : ℕ) (h : ∀ i, DiophFn (f i)) :
    DiophFn fun v => ∑ i ∈ Finset.range n, f i v := by
  induction n with
  | zero => simpa using! const_dioph (α := α) 0
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih D+ h n

lemma if_dioph {f : (α → ℕ) → ℕ} (p : Bool) (h : DiophFn f) :
    DiophFn fun v => if p then f v else 0 := by
  cases p
  · simpa using! const_dioph (α := α) 0
  · simpa using h

lemma conds_dioph (k : ℕ) (prog : Prog) : Dioph {v : Fin 1 ⊕ ℕ × ℕ → ℕ |
    Conds k prog (v (inl 0)) (v (inr (0, 0))) (v (inr (0, 1))) (v (inr (0, 2))) (v (inr (0, 3)))
      (v (inr (0, 4))) (fun j => v (inr (1, j))) (fun i => v (inr (2, i)))
      (fun j => v (inr (3, j))) (fun j => v (inr (4, j))) (fun i => v (inr (5, i)))
      (fun j => v (inr (6, j)))} := by
  have x : DiophFn fun v : Fin 1 ⊕ ℕ × ℕ → ℕ => v (inl 0) := proj_dioph _
  have w (a i : ℕ) : DiophFn fun v : Fin 1 ⊕ ℕ × ℕ → ℕ => v (inr (a, i)) := proj_dioph _
  have Qs := Pell.pow_dioph (w 0 3) (w 0 0 D+ D.1)
  have BI := (w 0 2 D- D.1) D* w 0 4
  have one := ((w 0 2 D= Pell.pow_dioph (D.2) (w 0 1)) D∧ (D.(prog.length + 1) D< w 0 2)) D∧
    (w 0 3 D= ((D.2) D* w 0 2)) D∧ (((w 0 3 D- D.1) D* w 0 4) D= (Qs D- D.1))
  have two := all_dioph k (fun j _ => pre_dioph (w 1 j) BI) D∧
    all_dioph (prog.length + 1) (fun i _ => pre_dioph (w 2 i) (w 0 4)) D∧
    (sum_dioph (prog.length + 1) (w 2) D= w 0 4) D∧
    (w 2 prog.length D= Pell.pow_dioph (w 0 3) (w 0 0)) D∧ pre_dioph (D.1) (w 2 0)
  have three := all_dioph k fun j _ => pre_dioph (w 3 j) (w 0 4) D∧ pre_dioph (w 4 j) BI D∧
    ((w 1 j D+ BI) D= ((w 0 2 D* w 3 j) D+ w 4 j))
  have four : ∀ i < prog.length, Dioph {v : Fin 1 ⊕ ℕ × ℕ → ℕ | ∀ j a,
      prog[i]? = some (.inc j a) → v (inr (0, 3)) * v (inr (2, i)) ⪯ v (inr (2, a))} := by
    intro i _
    rcases h : prog[i]? with _ | ⟨j, a⟩ | ⟨j, a, b⟩
    · exact Dioph.ext true_dioph fun _ => by simp
    · exact Dioph.ext (pre_dioph (w 0 3 D* w 2 i) (w 2 a)) fun _ => by simp
    · exact Dioph.ext true_dioph fun _ => by simp
  have five : ∀ i < prog.length, Dioph {v : Fin 1 ⊕ ℕ × ℕ → ℕ | ∀ j a b,
      prog[i]? = some (.dec j a b) → v (inr (5, i)) ⪯ v (inr (2, i)) ∧
        v (inr (5, i)) ⪯ v (inr (3, j)) ∧
        v (inr (2, i)) + v (inr (3, j)) - v (inr (5, i)) ⪯ v (inr (0, 4)) ∧
        v (inr (0, 3)) * v (inr (5, i)) ⪯ v (inr (2, a)) ∧
        v (inr (0, 3)) * (v (inr (2, i)) - v (inr (5, i))) ⪯ v (inr (2, b))} := by
    intro i _
    rcases h : prog[i]? with _ | ⟨j, a⟩ | ⟨j, a, b⟩
    · exact Dioph.ext true_dioph fun _ => by simp
    · exact Dioph.ext true_dioph fun _ => by simp
    · refine Dioph.ext (pre_dioph (w 5 i) (w 2 i) D∧ pre_dioph (w 5 i) (w 3 j) D∧
        pre_dioph ((w 2 i D+ w 3 j) D- w 5 i) (w 0 4) D∧ pre_dioph (w 0 3 D* w 5 i) (w 2 a) D∧
        pre_dioph (w 0 3 D* (w 2 i D- w 5 i)) (w 2 b)) fun v => ?_
      constructor
      · rintro h j' a' b' e
        obtain ⟨rfl, rfl, rfl⟩ := Line.dec.inj (Option.some.inj e)
        exact h
      · exact fun h => h j a b rfl
  have six := (x D< w 0 3) D∧ all_dioph k fun j _ => (w 6 j D< w 0 3) D∧
    (((w 1 j D+ (w 6 j D* Qs)) D+ (w 0 3 D* sum_dioph prog.length
      fun i => if_dioph (isDec prog j i) (w 5 i))) D=
    ((if_dioph (decide (j = 0)) x) D+ (w 0 3 D* (w 1 j D+ sum_dioph prog.length
      fun i => if_dioph (isInc prog j i) (w 2 i)))))
  refine Dioph.ext (one D∧ two D∧ three D∧ all_dioph _ four D∧ all_dioph _ five D∧ six)
    fun v => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, by simpa using h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, by simpa using h6⟩
end

/-- A listable set is Diophantine. -/
theorem listed_dioph {S : ℕ → Prop} (h : Listed S) : Dioph {v : Fin 1 → ℕ | S (v 0)} := by
  obtain ⟨k, prog, hM, hk, hS⟩ := RegisterMachine.cert.2 S h
  refine Dioph.ext (ex_dioph (conds_dioph k prog)) fun v => ?_
  refine Iff.trans ?_ (hS (v 0))
  constructor
  · rintro ⟨w, C⟩
    exact determine hM C
  · intro h
    obtain ⟨s, c, B, Q, I, R, L, P, T, D, e, C⟩ := describe hM hk h
    exact ⟨fun
      | (0, 0) => s | (0, 1) => c | (0, 2) => B | (0, 3) => Q | (0, 4) => I
      | (1, j) => R j | (2, i) => L i | (3, j) => P j | (4, j) => T j | (5, i) => D i
      | (6, j) => e j | _ => 0, C⟩

/-! ### Polynomials with integer coefficients as finite objects -/

/-- A polynomial: a finite list of terms `c · v_{i₁} ⋯ v_{i_r}`, written as `(c, [i₁, …, i_r])`. -/
abbrev Pol := List (ℤ × List ℕ)

def eval (P : Pol) (v : ℕ → ℤ) : ℤ := (P.map fun m => m.1 * (m.2.map v).prod).sum

/-- `x, y₀, y₁, …`. -/
def point (x : ℕ) (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => y n

/-- `f` is a polynomial function. -/
def IsPol (f : (ℕ → ℤ) → ℤ) : Prop := ∃ P, ∀ v, eval P v = f v

lemma IsPol.mk (P : Pol) : IsPol (eval P) := ⟨P, fun _ => rfl⟩

lemma eval_append (P Q : Pol) (v : ℕ → ℤ) : eval (P ++ Q) v = eval P v + eval Q v := by
  simp [eval]

lemma eval_cons (m : ℤ × List ℕ) (P : Pol) (v : ℕ → ℤ) :
    eval (m :: P) v = m.1 * (m.2.map v).prod + eval P v := by simp [eval]

lemma IsPol.var (i : ℕ) : IsPol fun v => v i := ⟨[(1, [i])], by simp [eval]⟩
lemma IsPol.const (c : ℤ) : IsPol fun _ => c := ⟨[(c, [])], by simp [eval]⟩
lemma IsPol.add {f g} (hf : IsPol f) (hg : IsPol g) : IsPol fun v => f v + g v := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P ++ Q, fun v => by rw [eval_append, hP, hQ]⟩
lemma IsPol.mul {f g} (hf : IsPol f) (hg : IsPol g) : IsPol fun v => f v * g v := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨P.flatMap fun m => Q.map fun n => (m.1 * n.1, m.2 ++ n.2), fun v => ?_⟩
  beta_reduce
  rw [← hP, ← hQ]
  have one : ∀ m : ℤ × List ℕ, eval (Q.map fun n => (m.1 * n.1, m.2 ++ n.2)) v =
      m.1 * (m.2.map v).prod * eval Q v := by
    intro m
    clear hQ
    induction Q with
    | nil => simp [eval]
    | cons n Q ih =>
      rw [List.map_cons, eval_cons, ih, eval_cons, List.map_append, List.prod_append]; ring
  clear hP
  induction P with
  | nil => simp [eval]
  | cons m P ih => rw [List.flatMap_cons, eval_append, ih, one, eval_cons]; ring

/-- A polynomial in any variables uses finitely many of them. They can be numbered. -/
lemma number {γ : Type} [DecidableEq γ] {f : (γ → ℕ) → ℤ} (h : IsPoly f) :
    ∃ F : Finset γ, ∀ idx : γ → ℕ, ∃ P : Pol, ∀ (v : γ → ℕ) (u : ℕ → ℤ),
      (∀ g ∈ F, u (idx g) = v g) → eval P u = f v := by
  induction h with
  | proj i =>
    refine ⟨{i}, fun idx => ⟨[(1, [idx i])], fun v u h => ?_⟩⟩
    simpa [eval] using h i (by simp)
  | const n => exact ⟨∅, fun _ => ⟨[(n, [])], fun v u _ => by simp [eval]⟩⟩
  | sub _ _ hf hg =>
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun idx => ?_⟩
    obtain ⟨P, hP⟩ := hF idx
    obtain ⟨Q, hQ⟩ := hG idx
    obtain ⟨N, hN⟩ := (IsPol.mk P).add ((IsPol.const (-1)).mul (IsPol.mk Q))
    refine ⟨N, fun v u h => ?_⟩
    rw [hN]; beta_reduce
    rw [hP v u fun g hg => h g (by simp [hg]), hQ v u fun g hg => h g (by simp [hg])]
    ring
  | mul _ _ hf hg =>
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun idx => ?_⟩
    obtain ⟨P, hP⟩ := hF idx
    obtain ⟨Q, hQ⟩ := hG idx
    obtain ⟨N, hN⟩ := (IsPol.mk P).mul (IsPol.mk Q)
    refine ⟨N, fun v u h => ?_⟩
    rw [hN]; beta_reduce
    rw [hP v u fun g hg => h g (by simp [hg]), hQ v u fun g hg => h g (by simp [hg])]

/-- `S` is given by the polynomial `P`. -/
def Given (S : ℕ → Prop) (P : Pol) : Prop :=
  ∀ x, S x ↔ ∃ y : ℕ → ℕ, eval P (fun i => (point x y i : ℤ)) = 0

lemma dioph_given {S : ℕ → Prop} (h : Dioph {v : Fin 1 → ℕ | S (v 0)}) : ∃ P, Given S P := by
  classical
  obtain ⟨β, p, hp⟩ := h
  obtain ⟨F, hF⟩ := number p.isPoly
  let l : List β := F.toList.filterMap fun g => g.elim (fun _ => none) some
  have hl : ∀ b, inr b ∈ F → b ∈ l := fun b hb =>
    List.mem_filterMap.mpr ⟨inr b, by simpa using hb, rfl⟩
  obtain ⟨P, hP⟩ := hF (Sum.elim (fun _ => 0) fun b => l.idxOf b + 1)
  refine ⟨P, fun x => (hp fun _ => x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    refine ⟨fun n => (l[n]?.map t).getD 0, (hP _ _ ?_).trans ht⟩
    rintro (i | b) hg
    · rfl
    · change (((l[l.idxOf b]?.map t).getD 0 : ℕ) : ℤ) = t b
      rw [List.getElem?_idxOf (hl b hg)]; rfl
  · rintro ⟨y, hy⟩
    refine ⟨fun b => y (l.idxOf b), (hP _ _ ?_).symm.trans hy⟩
    rintro (i | b) _ <;> rfl

/-! ### A Diophantine set is listable: a program tests all values -/

lemma bounded (P : Pol) : ∃ m, ∀ v v' : ℕ → ℤ, (∀ i < m, v i = v' i) → eval P v = eval P v' := by
  induction P with
  | nil => exact ⟨0, fun _ _ _ => rfl⟩
  | cons a P ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (a.2.sum + 1), fun v v' h => ?_⟩
    rw [eval_cons, eval_cons, hm v v' fun i hi => h i (by omega)]
    congr 3
    refine List.map_congr_left fun i hi => h i ?_
    have := List.le_sum_of_mem hi
    omega

/-- The value is a difference of two functions with natural values that can be computed. -/
lemma parts (P : Pol) : ∃ a b : List ℕ → ℕ, Primrec a ∧ Primrec b ∧
    ∀ l : List ℕ, eval P (fun i => (l.getD i 0 : ℤ)) = a l - b l := by
  induction P with
  | nil => exact ⟨fun _ => 0, fun _ => 0, Primrec.const 0, Primrec.const 0, by simp [eval]⟩
  | cons m P ih =>
    obtain ⟨a, b, ha, hb, h⟩ := ih
    have hq : ∀ is : List ℕ, ∃ q : List ℕ → ℕ, Primrec q ∧ ∀ l : List ℕ,
        (is.map fun i => (l.getD i 0 : ℤ)).prod = q l := by
      intro is
      induction is with
      | nil => exact ⟨fun _ => 1, Primrec.const 1, by simp⟩
      | cons i is ih =>
        obtain ⟨q, hq, h⟩ := ih
        refine ⟨fun l => l.getD i 0 * q l, Primrec.nat_mul.comp
          ((Primrec.list_getD 0).comp Primrec.id (Primrec.const i)) hq, fun l => ?_⟩
        rw [List.map_cons, List.prod_cons, h]; push_cast; rfl
    obtain ⟨q, hq, hq'⟩ := hq m.2
    refine ⟨fun l => m.1.toNat * q l + a l, fun l => (-m.1).toNat * q l + b l,
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) hq) ha,
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) hq) hb, fun l => ?_⟩
    rw [eval_cons, h, hq']
    have : m.1 = m.1.toNat - (-m.1).toNat := by omega
    push_cast
    linear_combination (q l : ℤ) * this

theorem given_listed {S : ℕ → Prop} {P : Pol} (h : Given S P) : Listed S := by
  obtain ⟨a, b, ha, hb, hab⟩ := parts P
  have hl : Primrec fun p : ℕ × ℕ => p.1 :: Denumerable.ofNat (List ℕ) p.2 :=
    Primrec.list_cons.comp Primrec.fst ((Primrec.ofNat (List ℕ)).comp Primrec.snd)
  refine listProjection ⟨fun p => a (p.1 :: Denumerable.ofNat (List ℕ) p.2) =
    b (p.1 :: Denumerable.ofNat (List ℕ) p.2),
    ⟨inferInstance, (Primrec.eq.comp (ha.comp hl) (hb.comp hl)).decide.to_comp⟩, fun x => ?_⟩
  have test : ∀ l : List ℕ, a (x :: l) = b (x :: l) ↔
      eval P (fun i => (point x (fun n => l.getD n 0) i : ℤ)) = 0 := by
    intro l
    have : (fun i => (point x (fun n => l.getD n 0) i : ℤ)) =
        fun i => (((x :: l).getD i 0 : ℕ) : ℤ) := by
      funext i; cases i <;> rfl
    rw [this, hab]; omega
  rw [h x]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := bounded P
    refine ⟨Encodable.encode ((List.range m).map y), ?_⟩
    simp only [Denumerable.ofNat_encode]
    rw [test, ← hy]
    refine hm _ _ fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => simp [point, List.getD_eq_getElem?_getD, show i < m by omega]
  · rintro ⟨t, ht⟩
    exact ⟨_, (test _).mp ht⟩

/-! ### Step 5: the consequences -/

/-- The polynomial `F + x G + x²`. -/
def shifted (F G : Pol) (x : ℕ) : Pol :=
  F ++ ((List.replicate x G).flatten ++ List.replicate (x * x) (1, []))

lemma eval_shifted (F G : Pol) (x : ℕ) (v : ℕ → ℤ) :
    eval (shifted F G x) v = eval F v + x * eval G v + (x : ℤ) ^ 2 := by
  have h1 : ∀ n, eval (List.replicate n G).flatten v = n * eval G v := by
    intro n
    induction n with
    | zero => simp [eval]
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, eval_append, ih]; push_cast; ring
  have h2 : ∀ n, eval (List.replicate n (1, [])) v = n := by
    intro n; simp [eval]
  rw [shifted, eval_append, eval_append, h1, h2]; push_cast; ring

lemma shifted_computable (F G : Pol) : Computable (shifted F G) := by
  have h : Primrec fun x : ℕ => F ++ (((List.range x).flatMap fun _ => G) ++
      (List.range (x * x)).map fun _ => ((1, []) : ℤ × List ℕ)) :=
    Primrec.list_append.comp (Primrec.const F) (Primrec.list_append.comp
      (Primrec.list_flatMap Primrec.list_range (Primrec.const G).to₂)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp Primrec.id Primrec.id))
        (Primrec.const _).to₂))
  refine h.to_comp.of_eq fun x => ?_
  simp [shifted, List.flatMap_def, List.map_const']

/-- Values that are sums of four squares. -/
def four (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  v (4 * i) ^ 2 + v (4 * i + 1) ^ 2 + v (4 * i + 2) ^ 2 + v (4 * i + 3) ^ 2

lemma four_pol (i : ℕ) : IsPol fun v => four v i := by
  have sq (j : ℕ) : IsPol fun v => v j ^ 2 := by
    simpa only [pow_two] using (IsPol.var j).mul (IsPol.var j)
  exact ((((sq _).add (sq _)).add (sq _)).add (sq _))

lemma subst_pol (P : Pol) : IsPol fun v => eval P (four v) := by
  induction P with
  | nil => simpa [eval] using IsPol.const 0
  | cons m P ih =>
    simp only [eval_cons]
    refine ((IsPol.const _).mul ?_).add ih
    induction m.2 with
    | nil => simpa using IsPol.const 1
    | cons i is ih => simpa using (four_pol i).mul ih

/-- Lagrange: natural numbers are the sums of four squares of whole numbers. -/
lemma four_iff (Z : (ℕ → ℤ) → Prop) :
    (∃ w : ℕ → ℕ, Z fun i => w i) ↔ ∃ v : ℕ → ℤ, Z (four v) := by
  constructor
  · rintro ⟨w, hw⟩
    choose a b c d h using fun n => Nat.sum_four_squares (w n)
    refine ⟨fun n => if n % 4 = 0 then a (n / 4) else if n % 4 = 1 then b (n / 4) else
      if n % 4 = 2 then c (n / 4) else d (n / 4), ?_⟩
    convert hw using 1
    funext i
    simp only [four]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega,
      show (4 * i + 2) / 4 = i by omega, show (4 * i + 3) / 4 = i by omega, ← h i]
    push_cast; ring
  · rintro ⟨v, hv⟩
    refine ⟨fun i => (four v i).toNat, ?_⟩
    convert hv using 1
    funext i
    exact Int.toNat_of_nonneg (by unfold four; positivity)

/-- `S` and `x` belong to the polynomial `P² + (v₀ - x)²`. -/
lemma square_iff {S : ℕ → Prop} {P : Pol} (h : Given S P) (x : ℕ) :
    S x ↔ ∃ w : ℕ → ℕ, eval P (fun i => w i) ^ 2 + ((w 0 : ℤ) - x) ^ 2 = 0 := by
  rw [h x]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨point x y, by rw [hy]; simp [point]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hw
    replace h1 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
    replace h2 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
    refine ⟨fun n => w (n + 1), ?_⟩
    rw [← h1]; congr 1; funext i
    cases i with
    | zero => simp only [point]; omega
    | succ i => rfl

/-- logic.diagonal.mrdp.proof. A set of natural numbers is listable exactly if it is Diophantine.
There is a polynomial `P` such that no algorithm decides for every `x` whether `P(x, y) = 0` has a
solution `y` in natural numbers. No algorithm decides for every polynomial with integer
coefficients whether it has a zero in natural numbers, and none for zeros in whole numbers. -/
theorem cert : (∀ S : ℕ → Prop, Listed S ↔ Dioph {v : Fin 1 → ℕ | S (v 0)}) ∧
    (∃ P : Pol, ¬ ComputablePred fun x : ℕ =>
      ∃ y : ℕ → ℕ, eval P (fun i => (point x y i : ℤ)) = 0) ∧
    (¬ ComputablePred fun P : Pol => ∃ v : ℕ → ℕ, eval P (fun i => (v i : ℤ)) = 0) ∧
    ¬ ComputablePred fun P : Pol => ∃ v : ℕ → ℤ, eval P v = 0 := by
  obtain ⟨P, hP⟩ := dioph_given (listed_dioph haltListed.1)
  have hK := Undecidable.Halting.diagonal
  refine ⟨fun S => ⟨listed_dioph, fun h => ?_⟩, ⟨P, fun d => hK (d.of_eq fun x => (hP x).symm)⟩,
    fun d => hK ?_, fun d => hK ?_⟩
  · obtain ⟨P, hP⟩ := dioph_given h
    exact given_listed hP
  · have pol : IsPol fun v => eval P v * eval P v + v 0 * v 0 :=
      ((IsPol.mk P).mul (IsPol.mk P)).add ((IsPol.var 0).mul (IsPol.var 0))
    obtain ⟨F, hF⟩ := pol
    obtain ⟨G, hG⟩ := (IsPol.const (-2)).mul (IsPol.var 0)
    refine pull (shifted F G) (shifted_computable F G) (fun x => (square_iff hP x).trans ?_) d
    refine exists_congr fun w => ?_
    rw [eval_shifted, hF, hG]
    constructor <;> intro h <;> linear_combination h
  · have pol : IsPol fun v => eval P (four v) * eval P (four v) + four v 0 * four v 0 :=
      ((subst_pol P).mul (subst_pol P)).add ((four_pol 0).mul (four_pol 0))
    obtain ⟨F, hF⟩ := pol
    obtain ⟨G, hG⟩ := (IsPol.const (-2)).mul (four_pol 0)
    refine pull (shifted F G) (shifted_computable F G) (fun x => (square_iff hP x).trans ?_) d
    rw [four_iff fun u => eval P u ^ 2 + (u 0 - x) ^ 2 = 0]
    refine exists_congr fun v => ?_
    rw [eval_shifted, hF, hG]
    constructor <;> intro h <;> linear_combination h

end Arche.Lessons.MachinesAndEquations.ListableDiophantine
