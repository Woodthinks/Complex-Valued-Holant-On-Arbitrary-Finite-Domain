import Holant.MachineScanTerminal
import Holant.MachineScanBootstrap

/-! The projections read from the two primal flattenings initialize the
same scan as the specialized geometric active support. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Descent
open scoped Kronecker

variable {X Y B C K Ω : Type} [Field K] [Field Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype B] [Fintype C]
  {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap X Y Ω}

theorem BasisMap.Holds.kronecker_self {P : Channel.Op X} {Q : Matrix Y Y K} (h : a.Holds π ρ P Q) :
    (a.pair a).Holds π ρ (P ⊗ₖ P) (Q ⊗ₖ Q) := by
  obtain ⟨T,⟨L,rfl,rfl⟩,eq⟩ := h
  refine ⟨L.map π.reduce ⊗ₖ L.map π.reduce,⟨L ⊗ₖ L,?_,?_⟩,?_⟩
  · exact pair_map π.A.subtype L L
  · exact pair_map π.reduce L L
  · rw [pair_map,eq]
    simp only [BasisMap.push,BasisMap.pair,← Matrix.mul_kronecker_mul]

/-- Paired primal support determines the pushed projection uniquely even
when the product coordinate changes and the arithmetic field differ. -/
theorem BasisMap.holds_of_paired_range {P : Channel.Op X} {T : Matrix X X Ω} {Q : Matrix Y Y K}
    {F : Matrix Y B K} {G : Matrix Y C K}
    (specialized : Along π P T) (left : Images.Range F Q) (right : Images.Range G Qᵀ)
    (cand : Images.Align (F.map ρ) (G.map ρ) (a.push T)) : a.Holds π ρ P Q := by
  have map_range {Z : Type} [Fintype Z] {F : Matrix Y Z K} {Q : Matrix Y Y K}
      (h : Images.Range F Q) : Images.Range (F.map ρ) (Q.map ρ) := by
    obtain ⟨V,hV⟩ := h.spans
    exact ⟨by rw [← Matrix.map_mul,h.acts],V.map ρ,by rw [← Matrix.map_mul,hV]⟩
  exact ⟨T,specialized,(Images.align_unique (map_range left) (map_range right) cand).symm⟩

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart.Transfer
open scoped Classical Kronecker
open Conditional Replay Slot Change Assembly Filtration.Spectra Descent

variable {C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {π : Place Ω} {ρ : K →+* Ω}
  {a : (Σ v, I v) → BasisMap D E Ω} {d : ℕ}

theorem realizes_initial {W : N.Scan} {P : (Σ v, I v) → Matrix E E K}
    (shape : ∀ p, Fintype.card (W.slot p).U.J = 1 ∧ Fintype.card (W.slot p).U.L.I = 1)
    (compare : ∀ p, (a p).Holds π ρ (N.active p) (P p)) :
    Realizes (π := π) (ρ := ρ) a W (fun p => Page.whole (d := d) (P p ⊗ₖ P p)) :=
  fun p => Depicts.initial (shape p).2 (shape p).1 (compare p).kronecker_self

end Holant.Pauli.Sites.Scan
