import Holant.ResidueRegisteredNormalize
import Holant.ResidueRegisteredFreeValue
import Holant.ResidueRegisteredTransmission
import Holant.ClassicalLiftVisit
import Holant.ClassicalRouteLocalDeterminacy

/-! Local propagation changes a scalar center into a packet center exactly
on the branches which carry the source along a pure bond. -/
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

open Conditional History Toral
variable {v : V} (i j : W.Positions v)

def carries (a : W.LabelsAt v) (b : Prop) : Prop :=
  b ∧ ∃ (c : ℂ) (r : Ready (c • W.ketAt f v a)), r.Bond i j

include H hf in
theorem carries_iff (a : W.LabelsAt v) (b : Prop) {c : ℂ} (r : Ready (c • W.ketAt f v a)) :
    W.carries f i j a b ↔ b ∧ r.Bond i j := by
  refine ⟨?_,fun h => ⟨h.1,c,r,h.2⟩⟩
  rintro ⟨yes,c',r',bond⟩
  exact ⟨yes,bond_same_sector H hf r' r rfl bond⟩

include H hf in
theorem carried_value (ne : i ≠ j) (a : W.LabelsAt v) (b : Prop)
    {M R : Op ((D × D) × (D × D))}
    (src : PrefixValue ((W.item ⟨v,j.1⟩).L.position j.2 (a j.1)) b M)
    (pos : R.PosSemidef) (eq : R = expand (W.transition f v i j a) Mᵀ)
    {c : ℂ} (r : Ready (c • W.ketAt f v a)) :
    PrefixValue ((W.item ⟨v,i.1⟩).L.position i.2 (a i.1))
      (W.carries f i j a b) (powerAt pos 0) := by
  have hu := (W.grids v i.1).position_iso i.2 (a i.1)
  have hv := (W.grids v j.1).position_iso j.2 (a j.1)
  rw [propext (W.carries_iff f H hf i j a b r)]
  by_cases pure : r.Bond i j
  · obtain ⟨Q⟩ := pure.extract
    rw [W.transition_pure i j a hf r pure Q] at eq
    rw [and_iff_left pure]
    have value := through_pure hu hv (hf.proportional a r pure Q) src
    exact value.normalized hu pos one_ne_zero (by rw [one_smul]; exact eq)
  rw [W.transition_mixed i j a hf ne r pure] at eq
  rw [propext (iff_false_intro (fun h : b ∧ r.Bond i j => pure h.2))]
  subst R
  exact through_product hu hv src pos

omit [DecidableEq D] in
theorem mask_value (m : (W.item ⟨v,j.1⟩).J → Prop)
    (mark : ∀ u,m u → (W.item ⟨v,j.1⟩).Marked u j.2) (a : W.LabelsAt v) :
    let U := W.item ⟨v,j.1⟩
    PrefixValue (U.L.position j.2 (a j.1)) (m (a j.1)) (U.mask j.2 m mark (a j.1)) := by
  let U := W.item ⟨v,j.1⟩
  constructor
  · intro yes
    let P := U.recover (a j.1) j.2 (mark _ yes)
    exact ⟨P.n,P.group,P.T,dite_eq_left yes⟩
  exact fun no => U.mask_false _ mark no

end Holant.Pauli.Sites.Selection
