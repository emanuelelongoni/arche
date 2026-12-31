import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compare
noncomputable section
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Finset

abbrev Tests (p k : ℕ) := Fin p → ℕ → (Fin k → ℕ) → ℕ

variable {k p L s N : ℕ}

def sign (x y : ℕ) : Fin 3 := if x < y then 0 else if x = y then 1 else 2

def shade (f : Tests p k) (s : ℕ) (u : Fin (k+2) → ℕ) : Option (Fin p → Fin 3) :=
  if u 0 ≤ s+(k+2) then none else
    some fun j => sign (f j (u 0-(k+2)) (fun l => u l.succ.castSucc-(k+2)))
      (f j (u 0-(k+2)) (fun l => u l.succ.succ-(k+2)))

/-- Transfer a colouring of increasing tuples to the exact finite
subset formulation. The extra colour is for early tuples. -/
theorem tuples (f : Tests p k) (h : Forces (k+2) (3^p+1) (s+2*(k+2)) N) :
    ∃ (Y : Finset ℕ) (c : Option (Fin p → Fin 3)),
    Y ⊆ Icc 1 N ∧ s+2*(k+2) ≤ Y.card ∧ (∃ h : Y.Nonempty, Y.min' h ≤ Y.card) ∧
      ∀ u : Fin (k+2) → ℕ, StrictMono u → (∀ i, u i ∈ Y) → shade f s u = c := by
  let code := Fintype.equivFinOfCardEq (α := Option (Fin p → Fin 3))
    (show Fintype.card (Option (Fin p → Fin 3)) = 3^p+1 by simp)
  let paint (T : Finset ℕ) :=
    code (if e : T.card = k+2 then shade f s (T.orderEmbOfFin e) else none)
  obtain ⟨Y,sub,long,small,c,mono⟩ := h paint
  refine ⟨Y,code.symm c,sub,long,small,?_⟩
  intro u inc hu
  let T := univ.image u
  have ct : T.card = k+2 := by unfold T; rw [card_image_of_injective _ inc.injective]; simp
  have ht : (T : Set ℕ) ⊆ Y := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ T from hx)
    exact hu i
  have z := mono T ht ct
  have e : u = T.orderEmbOfFin ct :=
    orderEmbOfFin_unique ct (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) inc
  apply code.injective
  rw [Equiv.apply_symm_apply,e]
  simpa only [paint,dite_eq_left ct] using z

def Increasing (L : ℕ) (y : ℕ → ℕ) := ∀ ⦃i j⦄, i < j → j < L → y i < y j

lemma walk {y : ℕ → ℕ} (a : Increasing L y) (i : ℕ) (b : i < L) :
    y 0 + i ≤ y i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have : y i < y (i+1) := a (Nat.lt_succ_self i) b
    omega

def prepend (k a : ℕ) (v : ℕ → ℕ) : Fin (k+2) → ℕ :=
  Fin.cons a (fun i : Fin (k+1) => v i.val)

lemma prep {a : ℕ} {v : ℕ → ℕ} (hv : StrictMono v) (lo : a < v 0) :
    StrictMono (prepend k a v) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact lo
  exact hv (Nat.lt_succ_self j.val)

structure Lines (f : Tests p k) (x : ℕ → ℕ) (L : ℕ) (c : Fin p → Fin 3) : Prop where
  compare : ∀ (j : Fin p) (a : ℕ) (v : ℕ → ℕ), StrictMono v → a < v 0 → v k < L →
    sign (f j (x a) (fun i => x (v i.val)))
         (f j (x a) (fun i => x (v (i.val+1)))) = c j

/-- Shift down by the arity, giving k+2 more terms than the new first
element. Keep all comparisons, including ones not at that element. -/
theorem lines (f : Tests p k) (h : Forces (k+2) (3^p+1) (s+2*(k+2)) N) :
    ∃ (x : ℕ → ℕ) (L : ℕ) (c : Fin p → Fin 3), Increasing L x ∧
      s+2*(k+2) ≤ L ∧ x 0+(k+2) ≤ L ∧
      (∀ i < L, s+i < x i ∧ x i < N) ∧ Lines f x L c := by
  obtain ⟨Y,c,sub,long,⟨ne,small⟩,mono⟩ := tuples f h
  let L := Y.card
  let y (i : ℕ) := if hi : i < L then Y.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have ym (i : ℕ) (b : i < L) : y i ∈ Y := by
    simp only [y,dite_eq_left b]; exact orderEmbOfFin_mem _ _ _
  have inc : Increasing L y := by
    intro i j ij jl
    simp only [y,dite_eq_left jl,dite_eq_left (ij.trans jl)]
    exact (Y.orderEmbOfFin rfl).strictMono (show (⟨i,_⟩ : Fin L) < ⟨j,_⟩ from ij)
  have ys (u : Fin (k+2) → ℕ) (a : StrictMono u) (b : ∀ i, u i < L) :
      shade f s (y ∘ u) = c :=
    mono _ (fun i j e => inc (a e) (b j)) (fun i => ym _ (b i))
  have lm : s+2*(k+2) ≤ L := long
  have l0 : 0 < L := by omega
  have first : 1 ≤ y 0 := (mem_Icc.mp (sub (ym 0 l0))).1
  have nc : c ≠ none := by
    let u (i : Fin (k+2)) := s+(k+2)+i.val
    have hh := ys u (fun _ _ lt => Nat.add_lt_add_left lt _) (fun i => by unfold u; omega)
    have lt : s+(k+2) < y (u 0) := by
      have := walk inc (s+(k+2)) (by omega)
      simp only [u,Fin.val_zero,add_zero]
      omega
    rw [← hh,shade,Function.comp_apply,ite_eq_right (not_le.mpr lt)]
    simp
  obtain ⟨σ,rfl⟩ := Option.ne_none_iff_exists'.mp nc
  have high : s+(k+2) < y 0 := by
    have hh := ys Fin.val (fun _ _ lt => lt) (fun i => by omega)
    by_contra! p
    rw [shade,Function.comp_apply,Fin.val_zero,ite_eq_left p] at hh
    contradiction
  let x (i : ℕ) := y i - (k+2)
  have est (i : ℕ) (b : i < L) : s+i < x i ∧ x i < N := by
    have := walk inc i b
    have := (mem_Icc.mp (sub (ym i b))).2
    unfold x
    omega
  refine ⟨x,L,σ,?_,lm,?_,est,⟨?_⟩⟩
  · intro i j ij jl
    have := inc ij jl
    have := walk inc i (ij.trans jl)
    unfold x
    omega
  · have eq : y 0 = Y.min' ne := by
      rw [show y 0 = Y.orderEmbOfFin rfl ⟨0,l0⟩ from dite_eq_left l0,orderEmbOfFin_zero]
    unfold x L
    omega
  intro j a v hv lo up
  have bd (i : Fin (k+2)) : prepend k a v i < L := by
    refine Fin.cases ?_ (fun t => ?_) i
    · exact (lo.trans_le (hv.monotone (Nat.zero_le k))).trans up
    exact (hv.monotone (show t.val ≤ k by omega)).trans_lt up
  have eq := ys (prepend k a v) (prep hv lo) bd
  have ha := walk inc a (bd 0)
  rw [shade,show (y ∘ prepend k a v) 0 = y a from rfl,ite_eq_right (by omega)] at eq
  exact congrFun (Option.some.inj eq) j
variable {f : Tests p k} {x : ℕ → ℕ} {c : Fin p → Fin 3}

lemma sign_forced (h : Lines f x L c) (length : x 0+(k+2) ≤ L)
    (bound : ∀ j a u, f j a u ≤ a) (j : Fin p) : c j = 1 := by
  let v (i : ℕ) := f j (x 0) (fun u => x (i+1+u.val))
  let w (i : Fin (x 0+2)) : Fin (x 0+1) := ⟨v i.val,Nat.lt_succ_of_le (bound _ _ _)⟩
  have step (i : Fin (x 0+1)) : sign (w i.castSucc).val (w i.succ).val = c j := by
    have e := h.compare j 0 (fun u => i.val+1+u)
      (fun a b lt => Nat.add_lt_add_left lt _) (by omega) (by omega)
    simp only [w,v,Fin.val_castSucc,Fin.val_succ,add_assoc,add_comm 1] at e ⊢
    exact e
  have no (a : Function.Injective w) : False := by
    have := Fintype.card_le_of_injective w a
    simp at this
  by_contra hn
  by_cases z : c j = 0
  · apply no
    apply StrictMono.injective
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have a := (step i).trans z
    unfold sign at a
    split at a
    · change (w i.castSucc).val < (w i.succ).val
      assumption
    split at a <;> contradiction
  apply no
  apply StrictAnti.injective
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  have a := (step i).symm
  unfold sign at a
  split at a
  · exact (z a).elim
  split at a
  · exact (hn a).elim
  change (w i.succ).val < (w i.castSucc).val
  omega

/-- Concatenate a sorted tuple before a final run of consecutive
indices. Shifting the window one place at a time leaves the test fixed. -/
lemma move (h : Lines f x L c) (eq : ∀ j, c j = 1) (j : Fin p)
    (a T : ℕ) (u : Fin k → ℕ) (inc : StrictMono u) (lo : ∀ i, a < u i)
    (hi : ∀ i, u i < T) (_lt : a < T) (en : T+k ≤ L) :
    f j (x a) (x ∘ u) = f j (x a) (fun i => x (T+i.val)) := by
  let v (i : ℕ) := if b : i < k then u ⟨i,b⟩ else T+(i-k)
  have vi : StrictMono v := by
    intro i l il
    unfold v
    split <;> split
    · exact inc il
    · exact (hi _).trans_le (Nat.le_add_right _ _)
    · omega
    omega
  have win (i : ℕ) (b : i ≤ k) :
      f j (x a) (x ∘ u) = f j (x a) (fun t => x (v (i+t.val))) := by
    induction i with
    | zero =>
      congr 1
      funext t
      simp [v,t.isLt]
    | succ i ih =>
      have lo' : a < v i := by
        unfold v
        split
        · exact lo _
        omega
      have up : v (i+k) < L := by
        simp [v]
        omega
      have e := h.compare j a (fun t => v (i+t)) (vi.comp (fun _ _ lt =>
        Nat.add_lt_add_left lt _)) (by simpa using lo') up
      rw [eq,sign] at e
      split at e
      · contradiction
      split at e
      · rw [ih (by omega)]
        rename_i e'
        simpa only [add_assoc,add_comm 1] using e'
      contradiction
  rw [win k le_rfl]
  congr 1
  funext t
  simp [v]
/-- A list of length l in (m,N), on which a test with an anchor
and k more points depends only on the anchor. -/
structure Regular (f : Tests p k) (h : ℕ → ℕ) (l m N : ℕ) : Prop where
  inc : Increasing l h
  inside : ∀ i < l, m < h i ∧ h i < N
  same : ∀ j a, a < l → ∀ u v : Fin k → ℕ, StrictMono u → StrictMono v →
    (∀ i, a < u i ∧ u i < l) → (∀ i, a < v i ∧ v i < l) →
    f j (h a) (h ∘ u) = f j (h a) (h ∘ v)

/-- The large-to-regressive implication in the tuple form needed for
the finite demands. Leave the last k entries free and skip 2(k+2)
initial entries to land strictly above m. -/
theorem regressive {l : ℕ} (f : Tests p k) (bound : ∀ j a u, f j a u ≤ a)
    (room : l+k ≤ s) (h : Forces (k+2) (3^p+1) (s+2*(k+2)) N) :
    ∃ b, Regular f b l (s+2*(k+2)) N := by
  obtain ⟨x,L,c,inc,long,length,est,line⟩ := lines f h
  let d := 2*(k+2)
  have bd (i : ℕ) (e : i < l) : d+i < L-k := by unfold d; omega
  refine ⟨fun i => x (d+i),⟨?_,?_,?_⟩⟩
  · intro i j ij jl
    exact inc (Nat.add_lt_add_left ij d) (by have := bd j jl; omega)
  · intro i il
    obtain ⟨low,high⟩ := est (d+i) (by have := bd i il; omega)
    exact ⟨(by omega : s+d < x (d+i)),high⟩
  intro j a al u v iu iv hu hv
  have one (w : Fin k → ℕ) (iw : StrictMono w) (hw : ∀ i, a < w i ∧ w i < l) :=
    move line (sign_forced line length bound) j (d+a) (L-k) (fun i => d+w i)
      (fun i t lt => Nat.add_lt_add_left (iw lt) _) (fun i => Nat.add_lt_add_left (hw i).1 _)
      (fun i => bd _ (hw i).2) (bd _ al) (by omega)
  exact (one u iu hu).trans (one v iv hv).symm

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compare
