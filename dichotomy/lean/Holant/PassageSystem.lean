import Holant.PassageWire

/-! The contracted density agrees at the joint port. Taking the
conjugate of an entire path corrects the relative orientation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional Holant.Channel.Passage
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D B J : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    [Fintype B] [DecidableEq B]
    {X E : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)]
variable {A : ∀ i, Wire C D B (X i) (E i)} {i j k : J}
    {T : E j →ₗ[ℝ] E i} {W : E k →ₗ[ℝ] E j}

namespace Path

omit [DecidableEq B] [DecidableEq D] [Nonempty D] in
theorem ok (p : Path S A T) : Supported p.V :=
  ⟨by rw [p.second]; exact (A j).pos,by rw [p.first]; exact (A i).pos⟩

def rev (p : Path S A T) : Path S A (LinearMap.adjoint T) where
  l := p.r
  r := p.l
  K := p.K
  V := adj p.V
  allowed := adjoint p.allowed
  first := p.second
  second := by rw [adj_adj,p.first]
  moves := p.back
  back x := by rw [adj_adj,p.moves,LinearMap.adjoint_adjoint]

def flip (p : Path S A T) : Path S A T where
  l := !p.l
  r := !p.r
  K := p.K
  V := dual p.V
  allowed := by
    rw [Wire.opposite,Wire.opposite,Wire.mirror,Wire.mirror]
    exact conjugate p.allowed
  first := by rw [dual_sigma,p.first,Wire.symmetric]
  second := by rw [adj_dual,dual_sigma,p.second,Wire.symmetric]
  moves x := by rw [← (A j).flip x,dual_phi,p.moves,Wire.flip]
  back x := by rw [adj_dual,← (A i).flip x,dual_phi,p.back,Wire.flip]

def connect (H : Physical S) (p : Path S A T) (q : Path S A W) (h : p.r = q.l) :
    Path S A (T ∘ₗ W) where
  l := p.l
  r := q.r
  K := p.K × q.K
  V := Channel.Passage.join p.V q.V
  allowed := by
    have hp := p.allowed
    rw [h] at hp
    exact series H hp q.allowed ((A j).isometry q.l) ((A k).isometry q.r) q.ok
  first := by rw [Channel.Passage.first q.ok,p.first]
  second := by rw [Channel.Passage.second p.ok (p.second.trans q.first.symm),q.second]
  moves x := by rw [forward q.ok,q.moves,p.moves,LinearMap.comp_apply]
  back x := by
    rw [reverse p.ok (p.second.trans q.first.symm),p.back,q.back,LinearMap.adjoint_comp,
      LinearMap.comp_apply]

def chain (H : Physical S) (p : Path S A T) (q : Path S A W) : Path S A (T ∘ₗ W) :=
  if h : p.r = q.l then p.connect H q h else
    p.connect H q.flip (show p.r = !q.l from by revert h; cases p.r <;> cases q.l <;> decide)

omit [DecidableEq B] [Nonempty D] in
theorem partial_iso (H : Physical S) (p : Path S A T) (x : E j) :
    T (LinearMap.adjoint T (T x)) = T x := by
  have hm := matched H p.allowed ((A i).isometry _) ((A j).isometry _)
    (by rw [p.first,(A i).mass])
  apply (A i).faithful
  rw [← p.moves,← p.back,← p.moves,triple p.ok hm]

end Path

def system (H : Physical S) (A : ∀ i, Wire C D B (X i) (E i)) :
    Transport.System E where
  route T := Nonempty (Path S A T)
  rev h := h.map Path.rev
  chain h g := h.elim fun p => g.elim fun q => ⟨p.chain H q⟩
  partial_isometry h := h.elim fun p => p.partial_iso H

end Holant.Pauli.Passage
