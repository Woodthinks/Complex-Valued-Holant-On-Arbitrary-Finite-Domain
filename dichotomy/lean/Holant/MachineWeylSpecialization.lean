import Holant.MachineWeylChoice
import Holant.MachineWeylPhysical

/-!
# Specialization and unordered recovery of a Pauli chart

A single integral witness for two inverse coordinates and character
values suffices to certify the residue search. The order of the
labels, and extra zero labels, have no bearing on feasibility.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {O k L D I J G B : Type} [Fintype D] [DecidableEq D] [Field k]
  [Fintype G] [DecidableEq G] [AddCommGroup G] [AddCommGroup B]

theorem Coordinates.cover {Q : I → Matrix (D × D) (D × D) k}
    {R : J → Matrix (D × D) (D × D) k}
    {U : Matrix D G k} {V : Matrix G D k} {P : Characters G B k}
    (h : Coordinates Q U V P) (c : ∀ i, ∃ j, Q i = R j) :
    Coordinates R U V P := by
  refine ⟨h.forward,h.inverse,fun a b => ?_⟩
  obtain ⟨i,hi⟩ := h.line a b
  obtain ⟨j,hj⟩ := c i
  exact ⟨j,by rwa [← hj]⟩

theorem Applicable.cover {Q : I → Matrix (D × D) (D × D) k}
    {R : J → Matrix (D × D) (D × D) k} {d : ℕ}
    (h : Applicable d Q) (c : ∀ i, ∃ j, Q i = R j) :
    Applicable d R := by
  obtain ⟨A,B,_,_,_,_,_,ha,hb,U,V,P,z⟩ := h
  exact ⟨A,B,_,_,_,_,_,ha,hb,U,V,P,z.cover c⟩

variable [CommRing O] [Field L] [Fintype I] [Fintype B]

theorem specialize (u : O →+* L) (hu : Function.Injective u) (ρ : O →+* k)
    (hb : (Fintype.card B : k) ≠ 0)
    (Q : I → Matrix (D × D) (D × D) O) (U : Matrix D G O) (V : Matrix G D O)
    (v : B → G → O) (P : Characters G B L)
    (hp : ∀ b g, u (v b g) = P.val b g)
    (h : Coordinates (fun i => (Q i).map u) (U.map u) (V.map u) P) :
    HasChart G B (fun i => (Q i).map ρ) := by
  have e : u ∘ pack U V v = pack (U.map u) (V.map u) P.val := by
    funext i
    rcases i with ⟨d,g⟩|⟨g,d⟩|⟨b,g⟩
    · rfl
    · rfl
    · exact hp b g
  have lifted : (equations D I G B).Holds (data Q) (pack U V v) := by
    apply System.reflect _ u hu
    rw [e,show u ∘ data Q = data (fun i => (Q i).map u) from rfl]
    exact witness h
  exact (valid hb).mpr ⟨ρ ∘ pack U V v,(equations D I G B).change ρ lifted⟩

end Holant.Oracle.Chart.Weyl
