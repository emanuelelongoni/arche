import Arche.Lessons.Astra.ClaimsPolytopes1.Squeezed

/-! Walk the floor in order and the ceiling backwards. The list starts at the
origin. The original last coordinate is coordinate zero in this representation. -/
namespace Arche.Lessons.Astra.ClaimsPolytopes1.SqueezedWalk
open Arche.Lessons.Polytopes.Shared Squeezed
open Set
noncomputable section

variable {q : ℝ} {d : ℕ}

def path (q : ℝ) : (d : ℕ) → List (V d)
  | 0 => [0]
  | d+1 => (path q d).map (side q false) ++ (path q d).reverse.map (side q true)

theorem length_path (q : ℝ) (d : ℕ) : (path q d).length = 2^d := by
  induction d with
  | zero => simp [path]
  | succ d ih => simp [path, ih, pow_succ, mul_two]

theorem first_path (q : ℝ) (d : ℕ) : (path q d).head? = some 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have eq : side q false (0 : V d) = 0 := vector_ext (by simp) (by simp)
    simp [path,ih,eq]

theorem last_path (q : ℝ) (d : ℕ) :
    (path q (d+1)).getLast? = some (side q true (0 : V d)) := by
  simp [path,first_path]

theorem mem_path (hq : 0 < q) (hq' : q < 1/2) (x : V d) :
    x ∈ path q d ↔ x ∈ (cube q d).extremePoints ℝ := by
  induction d with
  | zero =>
    have h : x ∈ (cube q 0).extremePoints ℝ :=
      ⟨fun i => i.1.elim0, fun {_} _ {_} _ _ => Subsingleton.elim _ _⟩
    exact iff_of_true (List.mem_singleton.mpr (Subsingleton.elim _ _)) h
  | succ d ih =>
    rw [path,List.mem_append]
    constructor
    · rintro (h|h)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact side_vertex hq hq' false ((ih y).mp hy)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact side_vertex hq hq' true ((ih y).mp (List.mem_reverse.mp hy))
    · intro h
      have hh := (ih _).mpr (drop_vertex hq hq' h)
      obtain ⟨b,hb⟩ := endpoint h hq hq'
      cases b
      · exact .inl (List.mem_map.mpr ⟨_,hh,hb.symm⟩)
      · exact .inr (List.mem_map.mpr ⟨_,List.mem_reverse.mpr hh,hb.symm⟩)

def Up (q : ℝ) (x y : V d) := Adj (cube q d) x y ∧ height x < height y

theorem climb (hq : 0 < q) (hq' : q < 1/2) (d : ℕ) :
    (path q d).IsChain (Up q) := by
  induction d with
  | zero => simp [path]
  | succ d ih =>
    rw [path,List.isChain_append]
    refine ⟨?_,?_,?_⟩
    · apply List.isChain_map_of_isChain _ _ ih
      intro x y h
      exact ⟨side_adj hq hq' false h.1, by simpa using mul_lt_mul_of_pos_left h.2 hq⟩
    · rw [List.isChain_map,List.isChain_reverse]
      apply ih.imp
      intro x y h
      have he : Adj (cube q d) y x := ⟨h.1.1.symm, by rw [segment_symm]; exact h.1.2⟩
      refine ⟨side_adj hq hq' true he,?_⟩
      simpa using mul_lt_mul_of_pos_left h.2 hq
    · simp only [List.getLast?_map,List.head?_map,List.head?_reverse]
      cases e : (path q d).getLast? with
      | none => simp
      | some x =>
        have hx := (mem_path hq hq' x).mp (List.mem_of_getLast? e)
        simp only [Option.map_some, Option.mem_def,Option.some.injEq]
        rintro _ rfl _ rfl
        exact ⟨rise hq hq' hx,by simpa using gap hq hq' hx.1⟩

theorem ordered (hq : 0 < q) (hq' : q < 1/2) (d : ℕ) :
    (path q d).Pairwise (fun x y => height x < height y) := by
  have h : (path q d).IsChain (fun x y => height x < height y) :=
    (climb hq hq' d).imp fun _ _ e => e.2
  letI : IsTrans (V d) (fun x y => height x < height y) := ⟨fun _ _ _ => lt_trans⟩
  exact List.isChain_iff_pairwise.mp h

theorem corners (hq : 0 < q) (hq' : q < 1/2) (d : ℕ) :
    ((cube q d).extremePoints ℝ).ncard = 2^d := by
  classical
  have eq : (cube q d).extremePoints ℝ = ↑(path q d).toFinset := by
    ext x
    exact (mem_path hq hq' x).symm.trans List.mem_toFinset.symm
  have nd : (path q d).Nodup :=
    (ordered hq hq' d).imp fun _ _ h e => h.ne (congrArg height e)
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd,length_path]
