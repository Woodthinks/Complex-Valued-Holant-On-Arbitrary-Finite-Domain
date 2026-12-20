import Holant.ResidueRegisteredStarts
import Holant.ResidueRegisteredCarriedMask
import Holant.ResidueRegisteredAccumulate
import Holant.ClassicalRegisteredReach

/-! Physical realizability of all propagated registration flags. This
argument works on the original sector registers. A visit to a vertex
uses a single row of its common history, even along a self-loop. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change Slot Slot.Hilbert UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ v,Config (Local I (fun _ => D) v) → ℂ)
  (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p,SupportOf (marginal I (fun _ => D) f p) (N.active p))

open Oracle.Propagation

def covered (x : W.Point) : Prop :=
  (W.item x.1).Reached (fun u => W.hit f ⟨x.1,u⟩) x.2

include H hf hs in
theorem covered_closed : Closed (W.starts f) (W.link f) (W.covered f) := by
  constructor
  · rintro _ ⟨v,a,c,r,i,free,rfl⟩
    exact ⟨fun u => W.starts f ⟨⟨v,i.1⟩,u,i.2⟩,⟨v,a,c,r,i,free,rfl⟩,
      fun u => (closed (W.starts f) (W.link f)).1 ⟨⟨v,i.1⟩,u,i.2⟩,
      W.realize_starts f H hf hs v a i⟩
  intro x y reach link
  rcases link with e|e|⟨v,a,c,r,j,i,bond,rfl,rfl⟩
  · exact (W.reached_edge f H e).mp reach
  · exact (W.reached_edge f H e).mpr reach
  obtain ⟨m,ok,safe,src⟩ := reach
  have live : W.ketAt f v a ≠ 0 := fun e => ready_live r (by rw [e,smul_zero])
  exact ⟨W.carriedMask f i j m,⟨a,rfl,live,ok,c,r,bond.flip⟩,W.carriedMask_hit f i j m safe,
    W.realize_carriedMask f H hf hs i j m bond.2.1 a src safe⟩

include H hf hs in
theorem realize_hit (p : Σ v,I v) (i : (W.item p).L.I) :
    (W.item p).Realizes i (fun u => W.hit f ⟨p,u,i⟩) := by
  rcases p with ⟨v,t⟩
  apply (W.item ⟨v,t⟩).realize_reached i H (fun q => W.hit f ⟨⟨v,t⟩,q⟩)
  · rintro ⟨u⟩
    obtain ⟨a,_,_⟩ := W.branch_at_label hs v t u
    exact ⟨fun j => W.starts f ⟨⟨v,t⟩,j,i⟩,
      fun j => (closed (W.starts f) (W.link f)).1 ⟨⟨v,t⟩,j,i⟩,
      W.realize_starts f H hf hs v a ⟨t,i⟩⟩
  intro j hit
  exact least (W.starts f) (W.link f) (W.covered_closed f H hf hs) _ ⟨⟨v,t⟩,j,i⟩ hit

end Holant.Pauli.Sites.Selection
