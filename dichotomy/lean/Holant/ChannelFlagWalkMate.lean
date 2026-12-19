import Holant.ChannelFlagWalkFrame
import Holant.ChannelFlagWalkLimit

/-! A change to the opposite end of the physical link supplies the second
half of one step of the alternating path. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
open Channel.Filtration.Physical (Site Input)
open Link
variable {P : Plan pin A F} (B : P.Viewed)
variable (H : Holant.Pauli.Physical S)


variable {x y z : W.Point} {T : Matrix (SpaceAt x) (SpaceAt y) ℂ}

variable {f : Input ℂ D I} {n : ℕ}

theorem rebase {J Y Z X R : Type} [Fintype Z] [Fintype X] [Fintype R]
    [DecidableEq X] {K : J → Type} [∀ j,Fintype (K j)] [∀ j,DecidableEq (K j)]
    {i j : J} (e : i = j)
    {U : Matrix Y X ℂ} {V : Matrix R (K i) ℂ} {N' : Matrix Z (K j) ℂ}
    {Q : Matrix Y Z ℂ} {T : Matrix Z R ℂ} {A : Map ℂ X (K j)}
    (h : HEq (T * V) N') (hm : Q * N' = U * A.valᵀ) (hs : A.Scaled) :
    ∃ B : Map ℂ X (K i),HEq A B ∧ B.Scaled ∧ Link.Through U V (Q * T) B := by
  subst j
  exact ⟨A,HEq.rfl,hs,1,one_ne_zero,by rw [Matrix.mul_assoc,eq_of_heq h,hm,one_smul]⟩

abbrev onSite (x : W.Point) (s : D) :
    Matrix (SpaceAt x) (Channel.Filtration.Physical.Carrier (formats P H) (B.address H x s)) ℂ :=
  B.frame H (x,s)

abbrev ticket (f : Input ℂ D I) :=
  Compressed.named (B.name H) Prod.fst (B.frame H) f

variable (hal : Aligned N.sides pin) (ho : W.Opposite F)
    (hnorm : W.Normalized f A F) (hr : W.Recurrent f)
    (hp : W.Period f n) (hn : 0 < n)

include hal ho hnorm hr hp hn in
theorem crossed {x y : W.Point} {s t : D}
    (Q : Matrix (SpaceAt x) (SpaceAt y) ℂ)
    (M : Map ℂ (Channel.Filtration.Physical.Carrier (formats P H) (B.address H x s))
      (Channel.Filtration.Physical.Carrier (formats P H) (B.address H y t)))
    (e : ∀ z T,W.Wire y z T → W.Leap f x z (Q * T))
    (hm : Q * B.dualFrameAt H y t = B.onSite H x s * M.valᵀ)
    (hs : M.Scaled) (hx : ¬W.hit f x) (hy : ¬W.hit f y) :
    B.ticket H f (B.address H x s,!(pin x.1).2) (B.address H y t,(pin y.1).2) M := by
  obtain ⟨z,T,hw⟩ := wire_exists y
  obtain ⟨A',hA',ht,hv⟩ := rebase (K := Channel.Filtration.Physical.Carrier (formats P H))
    (i:=B.address H z t) (j:=B.address H y t) (Q:=Q) (U:=B.onSite H x s)
    (V:=B.onSite H z t) (N':=B.dualFrameAt H y t) (T:=T)
    (B.address_wire H hal hw t).symm (B.frame_wire H hal ho hw t) hm hs
  refine .inr ⟨(x,s),(z,t),A',rfl,B.name_wire H hal hw t,hA',?_⟩
  exact Compressed.Route.leap hnorm hr hp hn hx (mt (hw.hit f).mpr hy) (e _ _ hw) hv ht

end Plan.Viewed
end Holant.Pauli.Sites.Selection
