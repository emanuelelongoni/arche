import Arche.Lessons.Complexity.MachineClock
import Arche.Lessons.Astra.ClaimsHard1.Enum

namespace Arche.Lessons.Astra.ClaimsHard1.Books

open Arche.Lessons.Complexity.Machine

abbrev Word := List Bool
abbrev Book := Set Word
abbrev Index := ℕ → Option OTM

def fastYes (M : OTM) (A : Book) (x : Word) (t : ℕ) :=
  ∃ n ≤ t, ∃ f, M.Comp A x f n ∧ (f n).q ∈ M.acc

private lemma untouched {M : OTM} {A : Book} {x f n} (h : M.Comp A x f n) :
    ∀ j ≤ n, ∀ i, (f j).head i ≤ (j:ℤ) ∧
      ∀ z : ℤ, (j:ℤ) ≤ z → (f j).tape i z = M.blank := by
  intro j hj
  induction j with
  | zero => simp [h.1, TM.init]
  | succ j ih =>
    intro i
    obtain ⟨b,e⟩ := ih (by omega) i
    rcases (h.2 j hj).2 with ⟨_,d,g,μ,_,_,t,u⟩ | ⟨_,a⟩
    · constructor
      · rw [u]
        dsimp
        cases μ i <;> simp [Dir.int] <;> omega
      · intro z hz
        rw [t]
        simp only [Function.update_of_ne (show z ≠ (f j).head i by omega)]
        exact e z (by omega)
    · rw [a]
      exact ⟨by dsimp; omega, fun z hz => e z (by omega)⟩

private lemma transfer {M : OTM} {A B : Book} {x : Word} {t : ℕ}
    (agree : ∀ w : Word, w.length ≤ t → (w ∈ A ↔ w ∈ B)) :
    fastYes M A x t → fastYes M B x t := by
  rintro ⟨n, hn, f, h, yes⟩
  refine ⟨n, hn, f, ⟨h.1, ?_⟩, yes⟩
  intro j hj
  obtain ⟨a,b⟩ := h.2 j hj
  refine ⟨a, ?_⟩
  rcases b with b|⟨ask, eq⟩
  · exact .inl b
  have lim (w : Word) (hw : M.Written ((f j).tape M.o) w) : w.length ≤ t := by
    by_contra! bad
    have g := hw.1 j (by omega)
    rw [(untouched h j hj.le M.o).2 _ (by omega)] at g
    exact M.bit_blank _ g.symm
  have same : M.Yes A (f j) ↔ M.Yes B (f j) := by
    constructor
    · rintro ⟨w,ha,hw⟩
      exact ⟨w,(agree w (lim w hw)).mp ha,hw⟩
    · rintro ⟨w,hb,hw⟩
      exact ⟨w,(agree w (lim w hw)).mpr hb,hw⟩
  right
  exact ⟨ask,by
    by_cases u : M.Yes A (f j)
    · simpa only [OTM.answer,u,same.mp u,ite_true] using eq
    · simpa only [OTM.answer,u,mt same.mpr u,ite_false] using eq⟩

def code (i : ℕ) (x : Word) (t : ℕ) : Word :=
  List.replicate i false ++ [true] ++ x.flatMap (fun b => [false,b]) ++ [true] ++
    List.replicate t false

private lemma longer (i x t) : t < (code i x t).length := by
  simp [code]; omega

private lemma unique {i j x y t u} (e : code i x t = code j y u) :
    i = j ∧ x = y ∧ t = u := by
  induction i generalizing j with
  | succ i ih =>
    cases j with
    | zero => simp [code,List.replicate_succ] at e
    | succ j =>
      have e' : code i x t = code j y u := by simpa [code,List.replicate_succ] using e
      simpa using ih e'
  | zero =>
    cases j with
    | succ j => simp [code,List.replicate_succ] at e
    | zero =>
      refine ⟨rfl,?_⟩
      induction x generalizing y with
      | nil =>
        cases y <;> simp [code] at e
        exact ⟨rfl,e⟩
      | cons a x ih =>
        cases y with
        | nil => simp [code] at e
        | cons b y =>
          have h : a = b ∧ code 0 x t = code 0 y u := by simpa [code] using e
          exact ⟨by rw [h.1,(ih h.2).1],(ih h.2).2⟩

def wise (F : Index) (w : Word) : Prop :=
  ∃ i x t M, w = code i x t ∧ F i = some M ∧
    fastYes M {s | if _h : s.length < w.length then wise F s else False} x t
termination_by w.length

def oracle (F : Index) : Book := {w | wise F w}

theorem query (F : Index) (i : ℕ) (M : OTM) (h : F i = some M) (x : Word) (t : ℕ) :
    wise F (code i x t) ↔ fastYes M (oracle F) x t := by
  rw [wise]
  have agree (s : Word) (hs : s.length ≤ t) :
      (if _ : s.length < (code i x t).length then wise F s else False) ↔ wise F s := by
    simp [hs.trans_lt (longer i x t)]
  constructor
  · rintro ⟨j,y,u,N,e,k,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := unique e
    obtain rfl := Option.some.inj (h.symm.trans k)
    apply transfer _ r
    exact agree
  · intro r
    refine ⟨i,x,t,M,rfl,h,transfer ?_ r⟩
    exact fun s hs => (agree s hs).symm

def data (i K : ℕ) : Clock.Data where
  B := i+2
  K := K
  pre := ⟨List.replicate i false ++ [true], by simp⟩
  e b := ⟨[false,b],by simp⟩
  mid := ⟨[true],by simp⟩
  mark := ⟨[false],by simp⟩

lemma writes (i K : ℕ) (x : Word) :
    Clock.question (data i K) x = code i x ((x.length+2)^K - 1) := by
  have flat (n : ℕ) : (List.replicate n [false]).flatten = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp only [Clock.question, data, flat, code]

private lemma enough (n C k : ℕ) :
    C*(n+1)^k ≤ (n+2)^(C+1+k)-1 := by
  have h : C < (n+2)^(C+1) := lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_left (by omega : 2 ≤ n+2) C).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have p : 0 < (n+1)^k := by positivity
  rw [pow_add]
  have e := (Nat.mul_lt_mul_of_pos_right h p).trans_le
    (Nat.mul_le_mul_left ((n+2)^(C+1)) (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) k))
  omega

theorem certificate :
    (∃ A : Book, P A = NP A) ∧ (∃ B : Book, ∃ L ∈ NP B, L ∉ P B) := by
  constructor
  · obtain ⟨F, index⟩ := Enum.enumerate
    let A := oracle F
    refine ⟨A, (P_sub_NP A).antisymm ?_⟩
    rintro L ⟨M,C,k,accept,time⟩
    obtain ⟨i,N,hi,copy⟩ := index M
    have e : L = {x | Clock.question (data i (C+1+k)) x ∈ A} := by
      ext x
      change x ∈ L ↔ Clock.question (data i (C+1+k)) x ∈ A
      rw [writes, ← accept x]
      change M.Accepts A x ↔ wise F _
      rw [query F i N hi]
      constructor
      · rintro ⟨c,reach,acc⟩
        obtain ⟨f,n,hf,rfl⟩ := OTM.Reach.comp reach
        exact ⟨n,(time x f n hf).trans (enough _ _ _),(copy A x n).mp ⟨f,hf,acc⟩⟩
      · rintro ⟨n,_,r⟩
        obtain ⟨f,hf,acc⟩ := (copy A x n).mpr r
        exact ⟨_,OTM.Comp.reach hf _ le_rfl,acc⟩
    rw [e]
    exact Clock.in_P _ _
  · obtain ⟨B,hB⟩ := Arche.Lessons.Complexity.Machine.hidden
    by_contra! h
    exact hB ((P_sub_NP B).antisymm (fun _ hL => h B _ hL))

end Arche.Lessons.Astra.ClaimsHard1.Books
