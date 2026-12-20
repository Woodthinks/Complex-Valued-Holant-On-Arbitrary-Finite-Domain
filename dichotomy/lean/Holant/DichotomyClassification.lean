import Holant.RecognitionJoint
import Holant.ConnectedEquationFinite

/-! From the structural partition to exact evaluation. The row records
the projective one-wire action and its singular boundary. The column
decides whether the higher-arity obstruction can arise at all. Both
hard restrictions can be chosen with the smallest possible number of
vertices for their respective tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant
open Structure Oracle.Recognition _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

/-- The normalized positive condition on arbitrary complex minima
of the packed operators of connected bases. -/
def ConnectedTest : Prop :=
  ∀ H : Instance F, Many.Connected H → 0 < H.edges → Many.PackedMatched (Many.network H)

theorem connected_test_iff : ConnectedTest F ↔ Passes F := by
  rw [Many.directed_iff_connected]
  exact forall_congr' fun H => forall_congr' fun _ => forall_congr' fun _ =>
    Many.packedMatched_iff_representative H

omit [DecidableEq D] [Nonempty D] in
theorem language_presentation : ∃ a : Input F, a.language = F := by
  let x := fun z : FormatCoordinates F => F.entry z.1 z.2
  obtain ⟨a,e⟩ := input_exists F x (fun z => F.algebraic z.1 z.2)
  obtain ⟨t,b,y,h⟩ := a
  change y = x at e
  subst y
  exact ⟨⟨t,b,x,h⟩,rfl⟩

def MinimalObstructions : Prop :=
  ∃ (G : Gadget F) (H : Instance F),
    LeastGadget G ∧ LeastConnected H ∧ H.vertices ≤ G.vertices

omit [Nonempty D] in
theorem obstructions_of_classified (decide : Classified F) (hf : ¬ Passes F) :
    MinimalObstructions F := by
  obtain ⟨a,ea⟩ := language_presentation F
  obtain ⟨m,n,g,h,r,s,_,spec⟩ := decide
  have bad : ¬Passes a.language := by rwa [ea]
  rcases (spec a).2 with ok | ⟨i,j,_,_,_,_,_,gi,hj,le⟩
  · exact (bad ok.2.2.1).elim
  · rw [← ea]
    exact ⟨a.gadget (g i),a.base (h j),gi,hj,le⟩

/-- The test may be restricted to Q. All other cells are tractable.
A negative outcome certifies a hard problem on covers in both models. -/
def StructuralDichotomy : Prop :=
  (∃! rc, InCell F rc) ∧
  (∀ rc, InCell F rc → rc.2 ≠ .Q → Easy F) ∧
  ((Passes F ∧ ConnectedTest F ∧ Easy F) ∨
   (¬ Passes F ∧ ¬ ConnectedTest F ∧ InColumn F .Q ∧ Difficult F ∧ MinimalObstructions F))

theorem structural_of_classified (decision : Classified F) : StructuralDichotomy F := by
  have easy (hp : Passes F) : Easy F := by
    obtain ⟨a,ea⟩ := language_presentation F
    obtain ⟨_,_,_,_,_,_,_,spec⟩ := decision
    have pass : Passes a.language := by rwa [ea]
    rcases (spec a).2 with ok | ⟨_,_,_,_,_,hn,_⟩
    · rw [← ea]
      exact ok.2.2.2
    · exact (hn pass).elim
  refine ⟨cell_partition F,fun _ hc hn => easy (BinaryFactors.passes_off_Q hc.2 hn),?_⟩
  by_cases hp : Passes F
  · exact .inl ⟨hp,(connected_test_iff F).mpr hp,easy hp⟩
  have ob := obstructions_of_classified F decision hp
  refine .inr ⟨hp,mt (connected_test_iff F).mp hp,BinaryFactors.failure_column hp,?_,ob⟩
  obtain ⟨G,_,hg,_⟩ := ob
  exact restriction_hard hg.2.2.1

theorem structural_iff_full :
    (∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      StructuralDichotomy F) ↔ FullDichotomy := by
  constructor
  · intro h V _ _ _ L
    rcases (h V L).2.2 with yes | no
    · exact ⟨fun _ => yes.2.2,fun hf => (hf yes.1).elim⟩
    · obtain ⟨hf,_,_,hard,G,_,hg,_⟩ := no
      exact ⟨fun hp => (hf hp).elim,fun _ => ⟨hard,G,hg.1,hg.2.2.1⟩⟩
  · exact fun full _ _ _ _ L => structural_of_classified L (classified L full)

end Holant
