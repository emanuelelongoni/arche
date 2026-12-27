import Mathlib
namespace Arche.Lessons.Astra.PermutationsAlternatingGroup1.Smaller
open Equiv Equiv.Perm Subgroup
variable {X : Type*} [DecidableEq X]

def C (a b c : X) := swap a b * swap b c

lemma rot {a b c : X} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    C a b c = C b c a := by
  ext x
  simp only [C, mul_apply, swap_apply_def]
  grind

lemma rev {a b c : X} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    (C a b c)⁻¹ = C a c b := by
  rw [rot ac bc.symm ab]
  simp only [C, mul_inv_rev, swap_inv, swap_comm c b, swap_comm b a]

lemma relabel {H : Subgroup (Perm X)} {a b c : X} {g : Perm X}
    (hg : g ∈ H) (hc : C a b c ∈ H) : C (g a) (g b) (g c) ∈ H := by
  have h := H.mul_mem (H.mul_mem hg hc) (H.inv_mem hg)
  unfold C at *
  rw [← mul_assoc, mul_swap_eq_swap_mul g, mul_assoc _ g, mul_swap_eq_swap_mul g, ← mul_assoc, mul_inv_cancel_right] at h
  exact h

variable [Fintype X]

lemma even {a b c d : X} (ab : a ≠ b) (cd : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup X := by
  rw [mem_alternatingGroup, map_mul, sign_swap ab, sign_swap cd, neg_mul_neg, one_mul]

lemma enoughCycles {H : Subgroup (Perm X)}
    (all : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → C a b c ∈ H) : alternatingGroup X ≤ H := by
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show (fun x => g x) ≠ fun x => x from
    fun e => hg.isCycle.ne_one (Equiv.ext (congrFun e)))
  have hs := mem_supportFinset_iff.mpr ha
  have nd := hg.nodup_iff_mem_supportFinset.mpr hs
  simp at nd
  rw [hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr hs]
  exact all _ _ _ nd.1.1 (g.injective.ne nd.1.1) nd.1.2

lemma anchored {H : Subgroup (Perm X)} {a b : X} (ab : a ≠ b)
    (gen : ∀ i, i ≠ a → i ≠ b → C a b i ∈ H) : alternatingGroup X ≤ H := by
  have second (i j : X) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (ij : i ≠ j) :
      C b i j ∈ H := by
    have h := relabel (gen i ia ib) (gen j ja jb)
    simpa [C,Perm.mul_apply,swap_apply_def,ab,ab.symm,ia.symm,ia,ib,ja,jb,ij.symm] using h
  have first (i j : X) (ia : i ≠ a) (ja : j ≠ a) (ij : i ≠ j) : C a i j ∈ H := by
    by_cases ib : i = b
    · subst i; exact gen j ja ij.symm
    by_cases jb : j = b
    · subst j; rw [← rev ab (Ne.symm ib) ia.symm]; exact H.inv_mem (gen i ia ib)
    have h := relabel (gen i ia ib) (second j i ja jb ia ib ij.symm)
    rw [rot ia.symm ij ja.symm]
    simpa [C,Perm.mul_apply,swap_apply_def,ab,ab.symm,ia.symm,ia,ib,ja,jb,ij.symm] using h
  have away (i j k : X) (ia : i ≠ a) (ja : j ≠ a) (ka : k ≠ a)
      (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : C i j k ∈ H := by
    by_cases ib : i = b
    · subst i; exact second _ _ ja ij.symm ka ik.symm jk
    by_cases jb : j = b
    · subst j; rw [rot ij jk ik]; exact second _ _ ka jk.symm ia ij ik.symm
    by_cases kb : k = b
    · subst k; rw [rot ij jk ik, rot jk ik.symm ij.symm]; exact second _ _ ia ik ja jk ij
    have h := relabel (H.inv_mem (gen i ia ib)) (first j k ja ka jk)
    rw [rev ab (Ne.symm ib) ia.symm] at h
    simpa [C,Perm.mul_apply,swap_apply_def,ab,ia.symm,ja,jb,ka,kb,ij.symm,ik.symm] using h
  apply enoughCycles
  intro i j k ij jk ik
  by_cases ia : i = a
  · subst i; exact first _ _ ij.symm ik.symm jk
  by_cases ja : j = a
  · subst j; rw [rot ij jk ik]; exact first _ _ jk.symm ij ik.symm
  by_cases ka : k = a
  · subst k; rw [rot ij jk ik, rot jk ik.symm ij.symm]; exact first _ _ ia ja ij
  exact away i j k ia ja ka ij jk ik

variable {n : ℕ}

def fan (n : ℕ) := {g : Perm (Fin n) | ∃ a b i : Fin n, a.val = 0 ∧ b.val = 1 ∧ 2 ≤ i.val ∧ g = C a b i}
def row (n : ℕ) := {g : Perm (Fin n) | ∃ a b i : Fin n, b.val = a.val+1 ∧ i.val = b.val+1 ∧ g = C a b i}
def doubles (X : Type*) [DecidableEq X] := {g : Perm X | ∃ a b c d : X, [a,b,c,d].Nodup ∧ g = swap a b * swap c d}

lemma next {a b : Fin n} (ha : a.val = 0) (hb : b.val = 1)
    (i : Fin n) (hi : 2 ≤ i.val) : C a b i ∈ closure (row n) := by
  let H := closure (row n)
  have base (j : Fin n) (hj : j.val = 2) : C a b j ∈ H :=
    subset_closure ⟨a,b,j,by omega,by omega,rfl⟩
  have step (u v w : Fin n) (hu : v.val = u.val + 1) (hv : w.val = v.val + 1) :
      C u v w ∈ H := subset_closure ⟨u,v,w,hu,hv,rfl⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m generalizing i with
  | zero => exact base i hm
  | succ m ih =>
    let j : Fin n := ⟨2+m,by omega⟩
    have hj : j.val = 2+m := rfl
    have prev := ih j rfl
    by_cases h : m = 0
    · have e := relabel (H.inv_mem (step b j i (by omega) (by omega))) prev
      rw [rev (show b ≠ j by omega) (show j ≠ i by omega) (show b ≠ i by omega)] at e
      have eq : C a i b ∈ H := by
        convert e using 1
        congr 2 <;> simp [C,Perm.mul_apply,swap_apply_def] <;> split_ifs <;> omega
      rw [← rev (show a ≠ i by omega) (show i ≠ b by omega) (show a ≠ b by omega)]
      exact H.inv_mem eq
    let u : Fin n := ⟨1+m,by omega⟩
    have hu : u.val = 1+m := rfl
    have e := relabel (step u j i (by omega) (by omega)) prev
    change C a b i ∈ H
    convert e using 1
    congr 2 <;> simp [C,Perm.mul_apply,swap_apply_def] <;> split_ifs <;> omega

lemma double_gen (hn : 5 ≤ Fintype.card X) : closure (doubles X) = alternatingGroup X := by
  apply le_antisymm
  · rw [closure_le]
    rintro _ ⟨a,b,c,d,nd,rfl⟩
    simp at nd
    exact even (by tauto) (by tauto)
  apply enoughCycles
  intro c d e cd de ce
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({c,d,e} : Finset X).card < Finset.univ.card by simp [cd,ce,de]; omega)
  simp at ha
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,c,d,e} : Finset X).card < Finset.univ.card by simp [ha,cd,ce,de]; omega)
  simp at hb
  have eq : swap a b * swap c d * (swap a b * swap d e) = C c d e := by
    ext x
    simp only [C, Perm.mul_apply, swap_apply_def]
    grind
  rw [← eq]
  exact mul_mem (subset_closure ⟨a,b,c,d,by simp; grind,rfl⟩)
    (subset_closure ⟨a,b,d,e,by simp; grind,rfl⟩)

lemma count (P : ℕ → ℕ → ℕ → Prop) (F : Set (Perm (Fin n)))
    (desc : ∀ g, g ∈ F ↔ ∃ a b c : Fin n, P a.val b.val c.val ∧ g = C a b c)
    (order : ∀ a b c, P a b c → a < b ∧ b < c)
    (uniq : ∀ a b a' b' c, P a b c → P a' b' c → a = a' ∧ b = b')
    (all : ∀ c, 2 ≤ c → ∃ a b, P a b c) : F.ncard = n - 2 := by
  let f (i : Fin (n-2)) : Fin n := ⟨i.val+2,by omega⟩
  have hf (i) : (f i).val = i.val+2 := rfl
  choose u v huv using fun i => all (f i).val (by rw [hf]; omega)
  have ho (i) := order _ _ _ (huv i)
  let a (i) : Fin n := ⟨u i,lt_trans ((ho i).1.trans (ho i).2) (f i).isLt⟩
  let b (i) : Fin n := ⟨v i,lt_trans (ho i).2 (f i).isLt⟩
  let g (i) := C (a i) (b i) (f i)
  have eq : F = Set.range g := by
    ext x
    rw [desc]
    constructor
    · rintro ⟨r,s,t,ht,rfl⟩
      obtain ⟨h1,h2⟩ := order _ _ _ ht
      let i : Fin (n-2) := ⟨t.val-2,by omega⟩
      have e : f i = t := Fin.ext (by rw [hf]; dsimp [i]; omega)
      have e' := huv i
      rw [e] at e'
      obtain ⟨h3,h4⟩ := uniq _ _ _ _ _ e' ht
      exact ⟨i,by unfold g; rw [show a i = r from Fin.ext h3, show b i = s from Fin.ext h4, e]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨a i,b i,f i,huv i,rfl⟩
  have support (i) : (g i).supportFinset = {a i,b i,f i} := by
    have h1 : (a i).val < (b i).val := (ho i).1
    have h2 : (b i).val < (f i).val := (ho i).2
    apply supportFinset_swap_mul_swap
    simp; omega
  have bound (i j) (h : g i = g j) : i.val ≤ j.val := by
    have hi : f i ∈ (g i).supportFinset := by simp [support]
    rw [h,support] at hi
    have h1 : (a j).val < (b j).val := (ho j).1
    have h2 : (b j).val < (f j).val := (ho j).2
    have := hf i
    have := hf j
    simp at hi
    omega
  have inj : Function.Injective g := fun i j h => Fin.ext (le_antisymm (bound i j h) (bound j i h.symm))
  rw [eq, Set.ncard_range_of_injective inj, Nat.card_fin]

theorem smaller (n : ℕ) (hn : 3 ≤ n) :
    (fan n).ncard = n-2 ∧ (row n).ncard = n-2 ∧
    closure (fan n) = alternatingGroup (Fin n) ∧ closure (row n) = alternatingGroup (Fin n) ∧
    (5 ≤ n → closure (doubles (Fin n)) = alternatingGroup (Fin n)) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have ab : a ≠ b := by omega
  refine ⟨?_,?_, ?_⟩
  · apply count (fun a b c => a = 0 ∧ b = 1 ∧ 2 ≤ c)
    · intro g; simp [fan,and_assoc]
    · intros; omega
    · intros; omega
    · exact fun c hc => ⟨0,1,rfl,rfl,hc⟩
  · apply count (fun a b c => b = a+1 ∧ c = b+1)
    · intro g; simp [row,and_assoc]
    · intros; omega
    · intros; omega
    · exact fun c hc => ⟨c-2,c-1,by omega,by omega⟩
  refine ⟨le_antisymm ?_ (anchored ab ?_),
    le_antisymm ?_ (anchored ab ?_), fun h => double_gen (by simpa using h)⟩
  · rw [closure_le]
    rintro _ ⟨x,y,z,hx,hy,hz,rfl⟩
    exact even (by omega) (by omega)
  · intro i ia ib
    exact subset_closure ⟨a,b,i,rfl,rfl,by omega,rfl⟩
  · rw [closure_le]
    rintro _ ⟨x,y,z,hx,hy,rfl⟩
    exact even (by omega) (by omega)
  · intro i ia ib
    exact next rfl rfl i (by omega)

end Arche.Lessons.Astra.PermutationsAlternatingGroup1.Smaller
