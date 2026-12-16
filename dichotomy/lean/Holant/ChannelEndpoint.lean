import Holant.ChannelDiscrete

/-!
# The nonproduct Gram endpoint

One self-adjoint invertible transfer with nonproduct Gram yields a graph
array on either the wire or the paired wire. Its entries in sector
coordinates are powers of two. The proof uses only directed contractions,
the algebraic simultaneous-power criterion, and finite-dimensional
projections onto commutants.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable {I : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Resolution.mul {P : I → Op X} (h : Resolution P) (f g : I → ℂ) :
    spectral P f * spectral P g = spectral P (fun i => f i * g i) := by
  conv => lhs; rhs; rw [spectral]
  rw [Matrix.mul_sum]
  conv => rhs; rw [spectral]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_smul,h.act,smul_smul,mul_comm]

theorem Resolution.invertible {P : I → Op X} (h : Resolution P) {f : I → ℂ}
    (hf : ∀ i, f i ≠ 0) : IsUnit (spectral P f) := by
  refine ⟨⟨spectral P f,spectral P fun i => (f i)⁻¹,?_,?_⟩,rfl⟩
  · rw [h.mul]
    simp only [mul_inv_cancel₀ (hf _),spectral,one_smul,h.sum]
  · rw [h.mul]
    simp only [inv_mul_cancel₀ (hf _),spectral,one_smul,h.sum]

theorem DiagonalGraph.resolution {P : I → Op X} {W : Matrix I I ℝ}
    (g : DiagonalGraph P W) : Resolution P := ⟨g.idem,g.orth,g.total⟩

theorem DiagonalGraph.invertible {P : I → Op X} {W : Matrix I I ℝ}
    (g : DiagonalGraph P W) : IsUnit (graphArray P W) := by
  rw [graph_spectral]
  exact g.resolution.square.invertible (fun i => Complex.ofReal_ne_zero.mpr (g.positive _ _).ne')

/-- The degree-independent target of interpolation. Its weight matrix
is rational regardless of the entries of the original transfer. -/
def GraphIn (S : Set (Op (X × X))) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (P : I → Op X) (b : I → I → ℤ),
    DiagonalGraph P (weights b) ∧ tab (graphArray P (weights b)) ∈ cone (tab '' S)

variable {H : Op (X × Y)} {P : I → Op X} {z : I → Y → Y → ℂ} {R : TypedReturns β}

omit [Fintype Y] [DecidableEq Y] in
theorem Sectors.resolution (s : Sectors H P z) : Resolution P :=
  ⟨fun i => (s.atom i).idem,s.orth,s.total⟩

theorem Sectors.to_graph [Nonempty X] [Nonempty Y]
    (s : Sectors H P z) (h : Interaction R τX τY H) (hn : H ≠ 0) (hc : Commuting H) :
    GraphIn (R.gates (τX.pair τX)) := by
  obtain ⟨L,b,he,ht⟩ := separate_array (contrastMatrix z) (s.contrast_pos h hc)
  have hs (i j : I) : b i j = b j i := by
    have hw : contrastMatrix z i j = contrastMatrix z j i := congrArg Complex.re (gramValue_symm z i j)
    have hh := congrArg L hw
    rwa [he,he,Int.cast_inj] at hh
  have hg : DiagonalGraph P (weights b) :=
    ⟨fun i => (s.atom i).herm,fun i => (s.atom i).idem,s.orth,fun i => (s.atom i).ne_zero,
      s.total,weights_positive b,weights_strict hs ht (s.nontrivial h hn)⟩
  refine ⟨I,inferInstance,P,b,hg,?_⟩
  have ha := h.contract.infinitesimal
  rw [s.coupling_eq h hc,graph_spectral] at ha
  rw [graph_spectral]
  exact s.resolution.square.insert R.one R.mul ha (weights_preserve he)

theorem Interaction.commuting_graph [Nonempty X] [Nonempty Y] (h : Interaction R τX τY H)
    (hn : H ≠ 0) (hc : Commuting H) : GraphIn (R.gates (τX.pair τX)) := by
  obtain ⟨_,_,s⟩ := h.sectors hc
  exact s.to_graph h hn hc

/-- A positive rational graph target from one invertible transfer.
The second alternative has two physical wires per graph wire. -/
theorem gram_graph {M : Op (X × X)} (hg : GramObstruction M) (hm : M ∈ R.gates (τX.pair τX)) :
    GraphIn (R.gates (τX.pair τX)) ∨ GraphIn (R.gates ((τX.pair τX).pair (τX.pair τX))) := by
  have : Nonempty X := by
    by_contra! he
    exact hg.2.2 ⟨0,0,Subsingleton.elim _ _⟩
  rcases gram_commuting hg hm with ⟨H,h,hn,hc⟩|⟨H,h,hn,hc⟩
  · exact Or.inl (h.commuting_graph hn hc)
  · exact Or.inr (h.commuting_graph hn hc)

end Holant.Channel.Mixing