import Holant.ChannelFlagOccupied
import Holant.DescentFibre

/-!
# A recursive family of physical charts

A complex lift can enter the induction as soon as some orbit limit
belongs to a physical cone. The chosen representative minimizes the
norm after restricting to that cone. Liveness in the residue field
rules out the zero limit, so all occupied local coordinates are defined.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]


def Family (v : Descent.Place k) (pin : (Σ u,I u) ≃ C × Bool) (X : Input v.A D I) : Prop :=
  ∃ T ∈ closure (orbit (Local.tensor pin (Descent.complexify v X))),
    ∃ S : Set (Gate (root C) D), Pauli.Physical S ∧ Has S T

structure Data (v : Descent.Place k) (pin : (Σ u,I u) ≃ C × Bool) (X : Input v.A D I) where
  op : Many.Op C D
  limit : op ∈ closure (orbit (Local.tensor pin (Descent.complexify v X)))
  nonzero : op ≠ 0
  balanced : Balanced op
  initial : Pauli.Physical (start op)
  form : Pure pin op

variable {X : Input v.A D I}

omit [Nonempty D] in
theorem limit_trans {V : Many.Op C D} (h : U ∈ closure (orbit T))
    (g : V ∈ closure (orbit U)) : V ∈ closure (orbit T) := by
  refine closure_minimal ?_ isClosed_closure g
  rintro _ ⟨u,rfl⟩
  exact translate h u

omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] [Nonempty D] in
theorem live_limit [IsAlgClosed k] {Z : Packed.Tensor k C D}
    (f : Descent.Fibre v (Descent.bundle v pin X) Z)
    (h : T ∈ closure (orbit (Local.tensor pin (Descent.complexify v X)))) : T ≠ 0 := by
  intro hz
  have ht := Packed.Specializes.of_limit h
  rw [hz,Packed.ofOperator_tensor] at ht
  apply (f.transfer (Y := 0) ?_).nonzero
  · funext i
    exact map_zero _
  rw [Descent.bundle_generic]
  have he : v.A.subtype ∘ (0 : Packed.Tensor v.A C D) =
      Packed.ofOperator (0 : Many.Op C D) := by
    funext i
    exact map_zero _
  rwa [he]

theorem Family.data [IsAlgClosed k] {Z : Packed.Tensor k C D} (h : Family v pin X)
    (f : Descent.Fibre v (Descent.bundle v pin X) Z) : Nonempty (Data v pin X) := by
  obtain ⟨T,ht,S,H,hg⟩ := h
  obtain ⟨U,hu,hb,hp⟩ := hg.balanced H
  have he := limit_trans ht hu
  have hn := live_limit f he
  obtain ⟨q⟩ := pure_limit pin he hn
  exact ⟨⟨U,he,hn,hb,hp,q⟩⟩

namespace Data
variable (d : Data v pin X)

def pool := Six.pool d.initial

omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] in
theorem valid : Pauli.Physical d.pool := Six.pool_valid d.initial

omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] in
theorem complete : Six.Complete d.pool := Six.pool_complete d.initial

omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] in
theorem generator : Has d.pool d.op := Six.pool_open d.initial (.generator d.op : Has (start d.op) d.op)

def sites : Sites d.pool I (fun _ => D) :=
  Six.pooled d.initial (d.form.sites d.nonzero d.balanced d.initial)

theorem occupied :
    (∑ c : C, Fintype.card (d.sites.Kept (pin.symm (c,false)))) ≤ Descent.size pin X :=
  d.form.occupied d.nonzero d.balanced d.initial d.limit

theorem pad_occupied {K : Type} [Zero K]
    (f : ∀ u, Change.Config (Pauli.Local I d.sites.Kept u) → K) :
    Descent.size pin (d.sites.pad f) ≤ Descent.size pin X :=
  d.form.pad_occupied d.nonzero d.balanced d.initial d.limit f

omit [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] [Nonempty D] in
theorem scales [Nonempty W] : ∃ c : W → ℂ, (∀ u, c u ≠ 0) ∧ ∏ u, c u = d.form.scale := by
  obtain ⟨a⟩ := ‹Nonempty W›
  refine ⟨fun u => if u = a then d.form.scale else 1,fun u => ?_,?_⟩
  · by_cases h : u = a <;> simp [h,d.form.live]
  simp

end Data
end Holant.Many.Restart
