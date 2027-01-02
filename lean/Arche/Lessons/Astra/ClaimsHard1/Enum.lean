import Arche.Lessons.Complexity.MachineHidden

/-! Renaming a machine preserves its nondeterministic computations with their exact lengths. -/
namespace Arche.Lessons.Astra.ClaimsHard1.Enum
open Arche.Lessons.Complexity.Machine
open OTM

section
variable {M : OTM} {I G Q : Type} {e : M.ι ≃ I} {u : M.Γ ≃ G} {v : M.Q ≃ Q}
  {A : Set (List Bool)} {x : List Bool}

private theorem forth_step {c c' : M.Conf} (h : M.Step A x c c') :
    (M.copy e u v).Step A x (forth c) (forth c') := by
  obtain ⟨h,h'⟩ := h
  refine ⟨by change v.symm (v c.q) ∉ M.acc ∪ M.rej; simpa using h,?_⟩
  rcases h' with ⟨n,d,g,μ,t,p,q,r⟩|⟨n,rfl⟩
  · refine .inl ⟨by change v.symm (v c.q) ∉ M.ask; simpa using n,d,fun i => u (g (e.symm i)),
      fun i => μ (e.symm i),?_,p,?_,?_⟩
    · simpa [copy,forth] using t
    · funext i z
      simp only [copy,forth,q,Function.update_apply]
      split <;> rfl
    · funext i
      simp only [forth,r]
  · refine .inr ⟨by change v.symm (v c.q) ∈ M.ask; simpa using n,?_⟩
    have y : (M.copy e u v).Yes A (forth c) ↔ M.Yes A c := by
      simp [Yes, Written, copy, forth]
    refine Cfg.ext ?_ rfl rfl rfl
    change v (M.answer A c) = (M.copy e u v).answer A (forth c)
    unfold answer
    by_cases k : M.Yes A c
    · rw [ite_eq_left k,ite_eq_left (y.mpr k)]
      simp [copy,forth]
    · rw [ite_eq_right k,ite_eq_right (mt y.mp k)]
      simp [copy,forth]

private theorem forth_comp {f t} (h : M.Comp A x f t) :
    (M.copy e u v).Comp A x (fun j => forth (f j)) t :=
  ⟨by simp [h.1,TM.init,copy,forth], fun i hi => forth_step (h.2 i hi)⟩

end

/-- Enumerate finite tables as in OTM.countable. Invalid codes are empty.
No determinism, halting assumption or choice of oracle is needed. -/
theorem enumerate : ∃ F : ℕ → Option OTM, ∀ M : OTM, ∃ i N, F i = some N ∧
    ∀ (A : Set (List Bool)) (x : List Bool) (t : ℕ),
      (∃ f, M.Comp A x f t ∧ (f t).q ∈ M.acc) ↔
      ∃ f, N.Comp A x f t ∧ (f t).q ∈ N.acc := by
  classical
  obtain ⟨f,hf⟩ : Countable (Σ a b c, Parts a b c) := inferInstance
  let G : (Σ a b c, Parts a b c) → Option OTM := fun s =>
    if h : Fit s.2.2.2 then some (build _ h) else none
  refine ⟨fun i => if h : ∃ s, f s = i then G h.choose else none, fun M => ?_⟩
  obtain ⟨a,b,c,e,u,v,p,h,eq⟩ := exists_build M
  have ex : ∃ s, f s = f ⟨a,b,c,p⟩ := ⟨_, rfl⟩
  refine ⟨f ⟨a,b,c,p⟩, M.copy e u v, ?_, fun A x t => ?_⟩
  · simp only [ex, ↓reduceDIte]
    rw [hf ex.choose_spec, ← eq]
    exact dite_eq_left h
  · constructor
    · rintro ⟨r,hr,ha⟩
      exact ⟨_,forth_comp hr,by change v.symm (v (r t).q) ∈ M.acc; simpa using ha⟩
    · rintro ⟨r,hr,ha⟩
      exact ⟨_,back_comp hr,ha⟩

end Arche.Lessons.Astra.ClaimsHard1.Enum
