import Holant.ClassicalRouteFrame

/-!
# Reduction of a family of maps with frame changes

Each integral matrix is read in two ways, in complex coordinates
and in the working residue field. The first reading uses a change
of frame at each endpoint. Forward functionality is entrywise.
Reflection of equality is proved by the separating trace form.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {X O K : Type} [Fintype X] [DecidableEq X] [CommRing O] [Field K]
  {a b c : Coordinates X ℂ} {φ : O →+* ℂ} {ρ : O →+* K}
  {M N : Map X X} {R T : MapOn X K}

def Rel (φ : O →+* ℂ) (ρ : O →+* K) (a b : Coordinates X ℂ)
    (M : Map X X) (R : MapOn X K) : Prop :=
  ∃ A : MapOn X O, A.map φ = a.reframe b M ∧ A.map ρ = R

theorem Rel.functional (hφ : Function.Injective φ) (h : Rel φ ρ a b M R)
    (g : Rel φ ρ a b M T) : R = T := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨B,hb,rfl⟩ := g
  have he : A = B := Matrix.ext fun i j => hφ (congrFun (congrFun (ha.trans hb.symm) i) j)
  rw [he]

theorem Rel.mul (h : Rel φ ρ a b M R) (g : Rel φ ρ b c N T) :
    Rel φ ρ a c (M * N) (R * T) := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨B,hb,rfl⟩ := g
  refine ⟨A * B,?_,?_⟩
  · rw [Matrix.map_mul,ha,hb,Coordinates.multiply]
  rw [Matrix.map_mul]

def form (A B : MapOn X O) : O :=
  ∑ i : X × X, ∑ j : X × X, B i j * A (i.2,i.1) (j.2,j.1)

omit [DecidableEq X] in
theorem form_map (ρ : O →+* K) (A B : MapOn X O) :
    ρ (form A B) = pairing (A.map ρ) (B.map ρ) := by
  simp only [form,map_sum,map_mul,pairing,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    backwards,Matrix.of_apply,Matrix.map_apply]

theorem Rel.zero (hφ : Function.Injective φ) (h : Rel φ ρ a b M R)
    (g : Rel φ ρ a b N T) (he : pairing M N = 0) : pairing R T = 0 := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨B,hb,rfl⟩ := g
  have hz : form A B = 0 := hφ (by rw [form_map,ha,hb,Coordinates.invariant,he,map_zero])
  rw [← form_map,hz,map_zero]

variable {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {U V : Placement α D X} {P Q A B : Op X} {p q : Prop}

theorem Rel.reflection (H : Physical S) (hφ : Function.Injective φ)
    (h : Rel φ ρ a b M R) (g : Rel φ ρ a b N R)
    (hs : Both S U V M N) (hp : Pᴴ = P)
    (hM : Step P Q A M p) (hN : Step P Q B N q)
    {P' Q' A' : Matrix X X K} {p' : Prop} (hR : Step P' Q' A' R p') :
    M = N := by
  by_contra he
  exact self_ne hR (h.zero hφ g (Both.separates H hs hp hM hN he))

end Route

end Holant.Pauli

