import Mathlib
namespace Arche.Lessons.Trees.TorsionFree
open HNNExtension NormalWord
variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
local notation "E" => HNNExtension G A B φ
local notation "L" => ℤˣ × G

def val (l : List (L)) : E := (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod
lemma app (l r : List (L)) : val φ (l ++ r) = val φ l * val φ r := by simp [val]

def orbit {H : Type*} [Group H] (w v : H) := ∃ r, v = r*w*r⁻¹
lemma rotate {H : Type*} [Group H] {w x y : H} (h : orbit w (x*y)) : orbit w (y*x) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨x⁻¹*r, by calc
    _ = x⁻¹*(x*y)*x := by group
    _ = _ := by rw [hr]; group⟩

def good (a b : L) := a.2 ∈ toSubgroup A B a.1 → a.1 = b.1
include φ in
lemma shorten (a b : L) (h : ¬good (A := A) (B := B) a b) :
    ∃ g : G, val φ [a,b] = of g := by
  unfold good at h
  obtain ⟨hm,ne⟩ := not_imp.mp h
  have hb := Int.units_ne_iff_eq_neg.mp (Ne.symm ne)
  refine ⟨(toSubgroupEquiv φ a.1 ⟨a.2,hm⟩ : G) * b.2, ?_⟩
  rcases a with ⟨u,x⟩
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp [val,hb, mul_assoc]
    erw [equiv_eq_conj (φ := φ),mul_assoc,mul_assoc]
  · simp [val,hb, mul_assoc]
    erw [equiv_symm_eq_conj (φ := φ),mul_assoc,mul_assoc]

def copies (l : List (L)) : ℕ → List (L)
  | 0 => []
  | k+1 => l ++ copies l k

lemma repeatChain (l : List (L)) (h : l.IsChain (good (A := A) (B := B)))
    (join : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, good (A := A) (B := B) a b)
    (k : ℕ) : (copies l k).IsChain (good (A := A) (B := B)) := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, List.isChain_append]
    refine ⟨h,ih,?_⟩
    cases l with
    | nil => simp
    | cons a l => cases k <;> simp [copies] at join ⊢; exact join

/-- x.grp.trees.torsion-free.solution. Minimise over conjugates, including the cyclic seam. -/
theorem torsionFree (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (w : E) (hw : IsOfFinOrder w) : w = 1 := by
  classical
  by_contra nw
  obtain ⟨k,hk,hpow⟩ := hw.exists_pow_eq_one
  let P := fun n => ∃ (g : G) (l : List (L)), l.length = n ∧ orbit w (of g * val φ l)
  have ex : ∃ n, P n := by
    obtain ⟨d⟩ := TransversalPair.nonempty G A B
    let v := w • (empty : NormalWord d)
    refine ⟨_,v.head,v.toList,rfl,1,?_⟩
    change v.prod φ = _
    simp [v,prod_smul,prod_empty]
  obtain ⟨g,l,hl,ho⟩ := Nat.find_spec ex
  have nonempty : l ≠ [] := by
    rintro rfl
    obtain ⟨r,hr⟩ := ho
    simp [val] at hr
    have hg : g^k = 1 := of_injective φ (by
      rw [map_pow,hr,conj_pow,hpow,map_one]; simp)
    rw [tf g (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hg⟩),map_one] at hr
    have : w = 1 := by calc
      _ = r⁻¹*(r*w*r⁻¹)*r := by group
      _ = 1 := by rw [← hr]; group
    exact nw this
  obtain ⟨p,a,rfl⟩ : ∃ p a, l = p ++ [a] := ⟨l.dropLast,_,(List.dropLast_append_getLast nonempty).symm⟩
  let v := p ++ [(a.1,a.2*g)]
  have len : v.length = Nat.find ex := by simpa [v] using hl
  have hv : orbit w (val φ v) := by
    have h := rotate ho
    simpa [v,app,val,mul_assoc] using h
  have front (x y : L) (r : List (L)) (he : (x::y::r).length = Nat.find ex)
      (hh : orbit w (val φ (x::y::r))) : good (A := A) (B := B) x y := by
    by_contra hb
    obtain ⟨b,hb⟩ := shorten φ x y hb
    change orbit w (val φ ([x,y] ++ r)) at hh
    rw [app,hb] at hh
    have := Nat.find_min' ex (m := r.length) ⟨b,r,rfl,hh⟩
    simp at he
    omega
  have chain : v.IsChain (good (A := A) (B := B)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y s r e
    rw [e,app] at hv
    apply front x y (r ++ s) (by rw [e] at len; simp at len ⊢; omega)
    rw [← List.cons_append, ← List.cons_append, app]
    exact rotate hv
  have seam : ∀ x ∈ v.getLast?, ∀ y ∈ v.head?, good (A := A) (B := B) x y := by
    intro x hx y hy
    obtain ⟨s,e⟩ := List.getLast?_eq_some_iff.mp hx
    rw [e] at hy hv len
    cases s with
    | nil =>
      simp at hy
      subst y
      exact fun _ => rfl
    | cons z s =>
      simp at hy
      subst y
      rw [app] at hv
      apply front x z s (by simpa using len)
      rw [show x::z::s = [x] ++ z::s from rfl, app]
      exact rotate hv
  have ev (n : ℕ) : val φ (copies v n) = val φ v ^ n := by
    induction n with
    | zero => simp [copies,val]
    | succ n ih => rw [copies,app,ih,pow_succ']
  obtain ⟨r,hr⟩ := hv
  let u : ReducedWord G A B := ⟨1,copies v k,repeatChain v chain seam k⟩
  have hu : u.prod φ = 1 := by
    change of (1:G) * val φ (copies v k) = _
    rw [ev,hr,conj_pow,hpow,map_one]; simp
  have hn := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ u
    (hu.symm ▸ of.range.one_mem)
  cases k with
  | zero => omega
  | succ k => simp [u,copies,v] at hn
end Arche.Lessons.Trees.TorsionFree
