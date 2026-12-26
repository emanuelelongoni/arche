import Arche.Lessons.Astra.FreeNielsenSchreier1.Walks

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Route

open SimpleGraph SimpleGraph.Walk Walks

variable {V G : Type*} [Group G] {Γ : SimpleGraph V} (ht : Γ.IsTree) (T : G → Set V)
  (con : ∀ g, (Γ.induce (T g)).Connected)
  (dis : ∀ {g h}, g ≠ h → Disjoint (T g) (T h))
  (S : Set G) (ne : ∀ s ∈ S, s ≠ 1)
  (bridge : ∀ g s, s ∈ S → ∃ p ∈ T g, ∃ q ∈ T (g*s), Γ.Adj p q)

include ht con dis ne bridge

/-- A walk follows the given list of crossings. Its first edge stays in the
initial translate or crosses into the first prescribed neighbour. -/
private theorem route (l : List G) (mem : ∀ s ∈ l, s ∈ S)
    (red : l.IsChain (fun a b => b ≠ a⁻¹))
    (g : G) (x y : V) (hx : x ∈ T g) (hy : y ∈ T (g*l.prod)) :
    ∃ p : Γ.Walk x y, Reduced p ∧ (l ≠ [] → 0 < p.length) ∧
      ∀ a b, s(a,b) ∈ p.edges.head? → a ∈ T g ∨ ∃ s ∈ l.head?, a ∈ T (g*s) := by
  induction l generalizing g x with
  | nil =>
    simp only [List.prod_nil, mul_one] at hy
    obtain ⟨p,hp,_⟩ := geodesic ht x y
    refine ⟨p,hp,by simp,fun a b hab => Or.inl ?_⟩
    exact convex ht (con g) hx hy p hp a
      (p.fst_mem_support_of_mem_edges (List.mem_of_mem_head? hab))
  | cons s l ih =>
    have hs := mem s (by simp)
    obtain ⟨u,hu,v,hv,e⟩ := bridge g s hs
    have neq : g ≠ g*s := fun h => ne s hs (mul_eq_left.mp h.symm)
    have apart := Set.disjoint_left.mp (dis neq)
    obtain ⟨p,hp,_⟩ := geodesic ht x u
    have pin := convex ht (con g) hx hu p hp
    rw [List.prod_cons,← mul_assoc] at hy
    rw [List.isChain_cons] at red
    obtain ⟨q,hq,_,first⟩ := ih (fun t ht => mem t (List.mem_cons_of_mem _ ht)) red.2
      (g*s) v hv hy
    have tail : Reduced (cons e q) := by
      rw [Reduced,edges_cons,List.isChain_cons]
      refine ⟨?_,hq⟩
      rintro _ he rfl
      rcases first u v he with huv|⟨t,ht,huv⟩
      · exact apart hu huv
      · have diff : g ≠ g*s*t := by
          intro eq
          rw [mul_assoc] at eq
          exact red.1 t ht (eq_inv_of_mul_eq_one_right (mul_eq_left.mp eq.symm))
        exact Set.disjoint_left.mp (dis diff) hu huv
    refine ⟨p.append (cons e q),?_,by simp,?_⟩
    · rw [Reduced,edges_append,List.isChain_append]
      refine ⟨hp,tail,?_⟩
      simp only [edges_cons,List.head?_cons,Option.mem_def]
      intro a ha b hb eq
      subst b
      have := Option.some.inj hb
      subst a
      exact apart (pin v (p.snd_mem_support_of_mem_edges (List.mem_of_mem_getLast? ha))) hv
    · intro a b hab
      rw [edges_append,edges_cons] at hab
      by_cases empty : p.edges = []
      · simp only [empty,List.nil_append,List.head?_cons,Option.mem_def,Option.some.injEq] at hab
        rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl hu
        · exact Or.inr ⟨s,rfl,hv⟩
      · have ha : s(a,b) ∈ p.edges.head? := by
          cases eq : p.edges with
          | nil => exact (empty eq).elim
          | cons => rw [eq] at hab; exact hab
        exact Or.inl (pin a (p.fst_mem_support_of_mem_edges (List.mem_of_mem_head? ha)))

theorem no_relation (l : List G) (mem : ∀ s ∈ l, s ∈ S)
    (red : l.IsChain (fun a b => b ≠ a⁻¹)) (nonempty : l ≠ []) : l.prod ≠ 1 := by
  intro rel
  obtain ⟨x,hx⟩ := (con 1).nonempty.some
  obtain ⟨p,hp,len,_⟩ := route ht T con dis S ne bridge l mem red 1 x x hx (by rwa [rel,mul_one])
  exact no_return ht p hp (len nonempty) rfl

end Arche.Lessons.Astra.FreeNielsenSchreier1.Route
