import Framework.PortActions

/-! At three distinct slots two sliding operations commute on the tensor. The commutator therefore annihilates every branching column, even for nonsymmetric tensors. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure PortSpan
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
variable (f : Tensor D n)
variable {A B : Matrix D D ℂ}

theorem Slides.site {f : Tensor D n} (u : Slides A f) (i j : Fin n) :
    act f i A=act f j A := u i j

theorem Slides.reverse {f : Tensor D n} (u : Slides A f) (t : Slides B f)
    (i j : Fin n) (d : i≠j) : act f i (A*B)=act f j (B*A) := by
  rw [← sequential,u.site i j,parallel _ _ _ d.symm,t.site i j,sequential]

theorem Slides.mul {f : Tensor D n} (u : Slides A f) (t : Slides B f)
    (c : Commute A B) : Slides (A*B) f := by
  intro i j
  by_cases d : i=j
  · subst i;rfl
  exact (u.reverse t i j d).trans (congrArg (act f j) c.eq.symm)

theorem exchange (u : Slides A f) (t : Slides B f)
    {i j k : Fin n} (p : i≠j) (q : i≠k) (r : j≠k) :
    act f i (A*B)=act f i (B*A) := by
  rw [u.reverse t _ _ p,t.reverse u _ _ r,u.reverse t _ _ q.symm]

theorem three (h : 3 ≤ n) (i : Fin n) :
    ∃ j k, i≠j ∧ i≠k ∧ j≠k := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  by_cases a : i=x
  · subst i;exact ⟨y,z,by simp [x,y,z,Fin.ext_iff]⟩
  by_cases b : i=y
  · subst i;exact ⟨x,z,by simp [x,y,z,Fin.ext_iff]⟩
  exact ⟨x,y,a,b,by simp [x,y,Fin.ext_iff]⟩

theorem commute_column (u : Slides A f) (t : Slides B f) (a : Aᵀ=A) (b : Bᵀ=B)
    (h : 3 ≤ n) (i : Fin n) (x : Fin n → D) :
    (A*B) *ᵥ slice f i x=(B*A) *ᵥ slice f i x := by
  obtain ⟨j,k,p,q,r⟩ := three h i
  have e := (column_test f i _ _).mp (exchange f u t p q r) x
  rw [transpose_mul,transpose_mul,a,b] at e
  exact e.symm

end Holant.Framework.Sliding
