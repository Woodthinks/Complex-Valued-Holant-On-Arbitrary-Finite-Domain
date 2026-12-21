import Framework.SplitProjector
import Framework.SlidingInduction

/-! A two-way split on even inputs includes the two compression matrices and a common list of at most d² queries. The summand to be evaluated may be specified after these queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable (pos : ∀ i, 0 < F.arity i) (even : ∀ i, Even (F.arity i))

def Split (k : ℕ) :=
  ∃ (n : Bool → ℕ) (Y : ∀ i, Matrix D (Fin (n i)) ℂ),
    n true=k ∧ n true+n false=Fintype.card D ∧
    (∀ i, 0 < n i ∧ n i < Fintype.card D) ∧
    ∃ b ≤ Fintype.card D ^ 2, ∃ (W : Diagram F Bool)
      (H : Fin b → Diagram F Bool) (c : Bool → Fin b → ℂ),
      W.eval=Systems.toTable 1 ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty), Realification.Connected G →
        G.eval F.entry Empty.elim=∑ i, G.eval (change F.entry (Y i)) Empty.elim ∧
        ∀ (e : E) (j : Bool), G.eval (change F.entry (Y j)) Empty.elim=
          ∑ i, c j i * (OpenEdge.query G e W (H i)).eval Empty.elim

include pos even

theorem two_way {P : Matrix D D ℂ} (p : Proper F.entry P) : Split F P.rank := by
  obtain ⟨b,l,W,H,c,w,z⟩ := DirectSum.recovery F (part P) p.orthogonal (p.resolves pos)
  choose Y u _ using fun i => Rank.symmetric (p.orthogonal.symm i)
  refine ⟨fun i => (part P i).rank,Y,rfl,p.sizes.1,p.sizes.2,b,l,W,H,c,w,?_⟩
  intro V E _ _ _ _ _ G t
  refine ⟨DirectSum.components G F.entry (part P) p.orthogonal (p.resolves pos) t Y u,?_⟩
  intro e j
  rw [transfer,u]
  exact z G e (DirectSum.even G (fun _ => even _) t e) j

theorem singular {A : Matrix D D ℂ} (a : Centre F.entry A) (s : ¬IsUnit A)
    (u : A≠0) :
    let k := (A^Fintype.card D).rank
    (k=0 ∧ ∃ (n : ℕ) (Y : Matrix D (Fin n) ℂ), n<Fintype.card D ∧
      n+2*A.rank=Fintype.card D+(A^2).rank ∧ Preserves F.entry n Y) ∨
    (0<k ∧ k≤A.rank ∧ Split F k) := by
  by_cases z : IsNilpotent A
  · exact .inl ⟨(nil_iff A).mp z,descent F.entry A a.symm z u a.slide⟩
  obtain ⟨P,p,y⟩ := projector a s z
  have r := stable_min A 1
  rw [pow_one] at r
  exact .inr ⟨Nat.pos_of_ne_zero (mt (nil_iff A).mpr z),r,y ▸ two_way F pos even p⟩

end Holant.Framework.Sliding
