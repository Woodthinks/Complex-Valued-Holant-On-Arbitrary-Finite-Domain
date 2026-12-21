import Framework.Peel

/-! Closing a wire either takes the trace of one factor or multiplies two factors. Both orientations are permitted because the monoid is transpose closed. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace Holant.Framework.Paths.Tile
open Matrix

variable {D B : Type} [Fintype D] [DecidableEq D]
variable {S : Family D}

theorem shorten {C : Set (Bool ⊕ B)} {f : (Bool ⊕ B → D) → ℂ} (h : Tile S C f)
    (l : .inl false ∉ C) (r : .inl true ∉ C) :
    ∃ g : (B → D) → ℂ, Tile S (Sum.inr ⁻¹' C) g ∧ ∀ x, f x=g (x ∘ Sum.inr) := by
  apply h.restrict Sum.inr_injective
  rintro ((_|_)|b) n
  · exact (l n).elim
  · exact (r n).elim
  exact ⟨b,rfl⟩

theorem contract {f : (Bool ⊕ B → D) → ℂ} (h : Tile S Set.univ f) (r : Reversible S) :
    Tile S Set.univ (fun x : B → D => ∑ y : D, f (Sum.elim (fun _ => y) x)) := by
  obtain ⟨j,C,M,g,d,u,v,m,c,s,t⟩ := h.peel r (Set.mem_univ (.inl false))
  rcases j with (_|_)|b
  · exact (d rfl).elim
  · obtain ⟨p,z,w⟩ := s.shorten u v
    have q : Sum.inr ⁻¹' C=Set.univ := by
      ext b
      have n : Sum.inr b ∈ C := by
        have y := c ▸ Set.mem_univ (Sum.inr b)
        simpa using y
      simp [n]
    rw [q] at z
    have e : (fun x : B → D => ∑ y : D, f (Sum.elim (fun _ => y) x))=
        (fun x => (∑ y, M y y)*p x) := by
      funext x
      simp only [t,w,Sum.elim_inl,Finset.sum_mul]
      rfl
    rw [e]
    exact z.scale _
  have inside : .inl true ∈ C := by
    have y := c ▸ Set.mem_univ (Sum.inl true)
    simpa using y
  obtain ⟨j,E,N,p,n,i,k,tN,rfl,z,w⟩ := s.peel r inside
  simp only [Set.mem_insert_iff,not_or] at u v
  rcases j with (_|_)|a
  · exact (u.2.1 rfl).elim
  · exact (n rfl).elim
  obtain ⟨p',z',w'⟩ := z.shorten u.2.2 i
  have q : (Set.univ : Set B)=insert b (insert a (Sum.inr ⁻¹' E)) := by
    ext j
    have y := c ▸ Set.mem_univ (Sum.inr j)
    simpa using y
  have e : (fun x : B → D => ∑ y : D, f (Sum.elim (fun _ => y) x))=
      (fun x => (Mᵀ*N) (x b) (x a)*p' x) := by
    funext x
    rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [t,w,w',mul_assoc]
    rfl
  rw [e,q]
  exact .link (ne_of_apply_ne _ v.2.1) v.2.2 k (S.mul_mem (r M m) tN) z'

end Holant.Framework.Paths.Tile
