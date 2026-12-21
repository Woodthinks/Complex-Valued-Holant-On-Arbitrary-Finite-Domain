import Framework.RectangularGraph
import Framework.Symmetric

/-! The rank and the query bound for a cut of arbitrary arity. The same factors serve all input graphs and the bound accounts for all multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Framework.Rectangular
open Matrix

variable {D L I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) {B : Bool → Type}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype L]
variable [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] {F : Alphabet D}

def matrix (W : Diagram F (Sigma B)) : Mat B D :=
  Matrix.of fun x y => W.eval (fun p =>
    match p with
    | ⟨false,i⟩ => x i
    | ⟨true,j⟩ => y j)

omit [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] in
theorem entries (W : Diagram F (Sigma B)) : W.eval=entry (matrix W) := by
  funext z
  apply congrArg W.eval
  funext p
  rcases p with ⟨_|_,j⟩ <;> rfl

theorem supply (W : Diagram F (Sigma B)) :
    Supply F E (matrix W) 1 W.vertices := by
  refine ⟨⟨Unit,inferInstance,fun _ => W,fun _ => 1,by simp,fun _ => le_rfl,fun C => ?_⟩⟩
  rw [Fintype.sum_unique,one_mul,answer C W (entries W)]

omit [DecidableEq D] in
theorem factors (M : Mat B D) :
    ∃ U : Ops B D (Fin M.rank), flatten U=M := by
  obtain ⟨X,Y,_,_,e,_,_⟩ := Rank.factor M
  exact ⟨(fun | false => X | true => Y),e.symm⟩

theorem compression (M : Mat B D) :
    ∃ U : Ops B D (Fin M.rank), flatten U=M ∧
    ∀ {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {r : I → ℕ} (G : Wiring r V E Empty) (H : (v : V) → Diagram F (Box G B v))
      {k w : ℕ}, Supply F E M k w →
      ∃ (S : Type) (_ : Fintype S) (C : S → Diagram F Empty) (c : S → ℂ),
        Fintype.card S ≤ k ∧
        (∀ i, (C i).vertices ≤ (∑ v, (H v).vertices)+Fintype.card E*w) ∧
        (Incidence.indexed G).eval (contract G H U) Empty.elim=∑ i, c i * (C i).eval Empty.elim := by
  obtain ⟨U,u⟩ := factors M
  refine ⟨U,u,?_⟩
  intro I V E _ _ _ _ r G H k w z
  obtain ⟨S,s,W,c,h,t,e⟩ := z.query
  refine ⟨S,s,fun i => filled (openEnds G H) (W i),c,h,fun i => ?_,?_⟩
  · rw [size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (t i)) _
  rw [evaluation,u]
  exact e _

end Holant.Framework.Rectangular
