import Mathlib
import Arche.Lessons.Undecidable.Universal

namespace Arche.Lessons.Undecidable.Complexity

open Universal Primrec
open scoped Classical

-- The bits of w+1, least significant first, with the final marker 1 removed.
def len (w : ℕ) := Nat.log 2 (w+1)

def tag : ℕ → ℕ → ℕ
  | 0,w => 2*w+1
  | e+1,w => 2*tag e w+2

lemma unique {e d w v : ℕ} (h : tag e w = tag d v) : e = d ∧ w = v := by
  induction e generalizing d with
  | zero => cases d <;> simp only [tag] at h <;> omega
  | succ e ih =>
    cases d with
    | zero => simp only [tag] at h; omega
    | succ d =>
      simp only [tag] at h
      obtain ⟨rfl,rfl⟩ := ih (d := d) (by omega)
      exact ⟨rfl,rfl⟩

lemma shift (w z : ℕ) (lo : 2*w+1 ≤ z) (hi : z ≤ 2*w+2) :
    len z = len w + 1 := by
  unfold len
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show w+1 ≠ 0 by omega)
    omega
  rw [pow_succ]
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w+1)
  omega

lemma cost (e w : ℕ) : len (tag e w) = len w + (e+1) := by
  induction e with
  | zero => exact shift w _ le_rfl (by simp [tag])
  | succ e ih => rw [tag,shift (tag e w) _ (by omega) le_rfl,ih]; omega

def Describes (p x : ℕ) := ∃ e w, tag e w = p ∧ x ∈ φ e w

lemma functional {p x y : ℕ} (h : Describes p x) (g : Describes p y) : x = y := by
  obtain ⟨e,w,rfl,hx⟩ := h
  obtain ⟨d,v,eq,hy⟩ := g
  obtain ⟨rfl,rfl⟩ := unique eq
  exact Part.mem_unique hx hy

lemma existsDesc (x : ℕ) : ∃ n, ∃ p, len p = n ∧ Describes p x := by
  obtain ⟨e,he⟩ := indexOfPart (Computable.id (α := ℕ)).partrec
  exact ⟨_,tag e x,rfl,e,x,rfl,by rw [he]; exact Part.mem_some _⟩

noncomputable def C (x : ℕ) := Nat.find (existsDesc x)

def Optimal := ∀ V : ℕ →. ℕ, Partrec V → ∃ c, ∀ w x, x ∈ V w → C x ≤ len w + c

lemma optimal : Optimal := by
  intro V h
  obtain ⟨e,rfl⟩ := indexOfPart h
  exact ⟨e+1,fun w x hx => Nat.find_min' (existsDesc x) ⟨_,cost e w,e,w,rfl,hx⟩⟩

lemma identity : ∃ c, ∀ x, C x ≤ len x + c := by
  obtain ⟨c,h⟩ := optimal _ (Computable.id (α := ℕ)).partrec
  exact ⟨c,fun x => h x x (Part.mem_some _)⟩

def words (n : ℕ) := Finset.Ico (2^n-1) (2^(n+1)-1 : ℕ)

lemma size (n : ℕ) : (words n).card = 2^n := by
  rw [words,Nat.card_Ico,pow_succ]
  have : 0 < 2^n := by positivity
  omega

lemma exactLength (n w : ℕ) : w ∈ words n ↔ len w = n := by
  rw [words,Finset.mem_Ico,len]
  constructor
  · intro h
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
  rintro rfl
  have := Nat.pow_log_le_self 2 (show w+1 ≠ 0 by omega)
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w+1)
  omega

lemma count (n k : ℕ) (_hk : k ≤ n) :
    ((words n).filter (fun x => C x < n-k)).card < 2^(n-k) := by
  choose p hp h using fun x => Nat.find_spec (existsDesc x)
  have inj : Function.Injective p := fun x y eq => functional (h x) (eq.symm ▸ h y)
  let bad := (words n).filter (fun x => C x < n-k)
  have sub : bad.image p ⊆ Finset.range (2^(n-k)-1) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    have lt : len (p x) < n-k := (hp x).trans_lt (Finset.mem_filter.mp hx).2
    have := Nat.lt_pow_of_log_lt (by decide : 1 < 2) lt
    exact Finset.mem_range.mpr (by omega)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at bound
  exact lt_of_le_of_lt bound (Nat.sub_lt (by positivity) (by decide))

lemma large (n : ℕ) : ∃ x, n ≤ C x := by
  by_contra! h
  have := count n 0 (Nat.zero_le _)
  simp [h,size] at this

lemma powTwo : Primrec (fun n : ℕ => 2^n) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) Primrec.id

lemma lenComp : Computable len := by
  let P (w i : ℕ) := w+1 < 2^(i+1)
  have ex (w : ℕ) : ∃ i, P w i :=
    ⟨len w,Nat.lt_pow_succ_log_self (by decide) _⟩
  have hp : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) :=
    ⟨_,(nat_lt.comp (succ.comp fst) (powTwo.comp (succ.comp snd))).decide.to_comp⟩
  apply (Computable.find (P := P) hp ex).of_eq
  intro w
  apply le_antisymm (Nat.find_min' (ex w) (show P w (len w) from
    Nat.lt_pow_succ_log_self (by decide) _))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (Nat.find_spec (ex w)))

def value (w : ℕ) := w+1 - 2^len w

lemma binary (n : ℕ) : ∃ w, value w = n ∧ len w = Nat.log 2 n + 1 := by
  let l := Nat.log 2 n + 1
  have hn : n < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  let w := 2^l+n-1
  have eq : w+1 = 2^l+n := by unfold w; omega
  have hl : len w = l := by
    rw [len,eq]
    apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ 2 l]; omega
  exact ⟨w,by rw [value,hl,eq]; omega,hl⟩

lemma impossible : ¬ Computable C := by
  intro hc
  let P (n x : ℕ) := n ≤ C x
  have hp : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) :=
    ⟨_,nat_le.decide.to_comp.comp Computable.fst (hc.comp Computable.snd)⟩
  have hv : Computable value := nat_sub.to_comp.comp Computable.succ (powTwo.to_comp.comp lenComp)
  have search := Computable.find (P := P) hp large
  obtain ⟨c,hc'⟩ := optimal _ (search.comp hv).partrec
  have bound (n : ℕ) : n ≤ Nat.log 2 n + 1 + c := by
    obtain ⟨w,hw,hl⟩ := binary n
    have b := hc' w _ (Part.mem_some _)
    change C (Nat.find (large (value w))) ≤ _ at b
    rw [hw,hl] at b
    exact (Nat.find_spec (large n)).trans b
  have b := bound (2^(c+3))
  rw [Nat.log_pow (by decide : 1 < 2)] at b
  have growth : 2*c+4 < 2^(c+3) := by
    clear b bound hc'
    induction c with
    | zero => decide
    | succ c ih => change 2*(c+1)+4 < 2^((c+3)+1); rw [pow_succ 2 (c+3)]; omega
  omega

/-- logic.diagonal.complexity-facts.proof. Prefix overhead, counting and first-word search. -/
theorem certificate : Optimal ∧ (∃ c, ∀ x, C x ≤ len x + c) ∧
    (∀ n k, k ≤ n → ((words n).filter (fun x => C x < n-k)).card < 2^(n-k)) ∧
    ¬ Computable C := ⟨optimal,identity,count,impossible⟩
end Arche.Lessons.Undecidable.Complexity
