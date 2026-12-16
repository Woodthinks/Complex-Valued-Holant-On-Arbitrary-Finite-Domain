import Holant.CookBlockProgram
import Holant.CookPoolUnit

/-!
# Simultaneous finite block realizations

The geometry and old gate labels can differ across the new alphabet.
Only the finite local site set and the internal slot counts are shared.
The source required for any finite request uses finitely many old gates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C W D : Type} {A B E : Bundle C} {ε : Bool} {ok : Answer → Prop}
variable {R : Presentation ℂ} {S : Set (Gate A D)}
variable [Fintype W] [Fintype C] [DecidableEq C] [Fintype D]

def blocks (B E : Bundle C) (W : Type) [Fintype W] (S : Set (Gate A D)) :
    Set (Gate B D) :=
  {M | ∃ J : Block A B E W (Gate A D), (∀ w, J.label w ∈ S) ∧ J.value id = M}

variable [Nonempty W]

theorem Pool.blocks (s : Pool ε ok R S) :
    Pool ε ok R (Directed.blocks B E W S) := by
  intro L _ T hT
  choose J hJ vJ using hT
  let old := fun p : L × W => (J p.1).label p.2
  let k := fun i => (⟨fun w => (i,w),(J i).entry,(J i).exit⟩ : Block A B E W (L × W))
  have p : Solver ε ok R old := s old (fun i => hJ i.1 i.2)
  have v : (fun i => (k i).value old) = T := funext vJ
  rw [← v]
  intro Y code G h
  exact p.substitute k G h

theorem Supply.blocks (s : Supply ε ok S) : Supply ε ok (Directed.blocks B E W S) := by
  obtain ⟨U,hU,alg,p⟩ := s
  exact ⟨U,hU,alg,fun R h => (p R h).blocks⟩

theorem FiniteSupply.blocks (s : FiniteSupply ε ok S) :
    FiniteSupply ε ok (Directed.blocks B E W S) := by
  intro U fin sub
  let : Fintype U := fin.fintype
  choose j hj vj using fun M : U => sub M.property
  let old := fun p : U × W => (j p.1).label p.2
  have g : Set.range old ⊆ S := by
    rintro _ ⟨p,rfl⟩
    exact hj p.1 p.2
  apply ((s _ (Set.finite_range old) g).blocks (B := B) (E := E) (W := W)).restrict
  intro M hM
  let m : U := ⟨M,hM⟩
  exact ⟨j m,fun i => ⟨(m,i),rfl⟩,vj m⟩

end Holant.Cook.Directed
