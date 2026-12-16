import Holant.SpecializationMatrix
import Holant.SpecializationCone
import Holant.ChannelEndpoint

/-! Algebraic graph arrays. The spectral decomposition used to find an
interaction may be complex. Simultaneous specialization retains the
entire resolution and its graph weights in the original algebraic cone. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Holant.Interpolation Holant.Channel Holant.Channel.Mixing Filter Matrix
open scoped Kronecker

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {P : I → Op X} {W : Matrix I I ℝ}

theorem diagonal_sub (h : DiagonalGraph P W) :
    ∀ᶠ k in along, DiagonalGraph (fun i => entry k (P i)) W := by
  have ort (i j : I) : ∀ᶠ k in along, i ≠ j → entry k (P i) * entry k (P j) = 0 := by
    filter_upwards [entry_mul (P i) (P j),entry_zero (I := X) (J := X)] with k hm hz
    exact fun ne => by rw [← hm,h.orth i j ne,hz]
  filter_upwards [eventually_all.mpr (fun i => entry_adj (P i)),
    eventually_all.mpr (fun i => entry_mul (P i) (P i)),
    eventually_all.mpr (fun i => eventually_all.mpr (ort i)),
    eventually_all.mpr (fun i => entry_ne (h.nonzero i)),entry_sum P,entry_one (I := X)]
    with k ha hi ho hn hs hu
  exact ⟨fun i => by rw [← ha,h.hermitian],fun i => by rw [← hi,h.idem],ho,hn,
    by rw [← hs,h.total,hu],h.positive,h.strict⟩

omit [DecidableEq X] in
theorem entry_graph (P : I → Op X) (hw : ∀ i j, IsAlgebraic ℚ (W i j : ℂ)) :
    ∀ᶠ k in along, entry k (graphArray P W) = graphArray (fun i => entry k (P i)) W := by
  apply entry_eq
  intro a b
  simp only [graphArray,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Tracks.sum
  intro i
  apply Tracks.sum
  intro j
  exact (Tracks.const (hw i j)).mul ((Tracks.own _).mul (Tracks.own _))

omit [DecidableEq X] in
theorem entry_cone {S : Set (Op X)} (h : AlgebraicSet (tab '' S))
    {M : Op X} (hm : tab M ∈ cone (tab '' S)) :
    ∀ᶠ k in along, tab (entry k M) ∈ cone (tab '' S) :=
  cone_sub h hm

theorem graph_endpoint {S : Set (Op (X × X))} (h : AlgebraicSet (tab '' S)) (g : GraphIn S) :
    ∃ (I : Type) (_fi : Fintype I) (P : I → Op X) (b : I → I → ℤ),
      DiagonalGraph P (weights b) ∧ tab (graphArray P (weights b)) ∈ cone (tab '' S) ∧
      ∀ i j, IsAlgebraic ℚ (graphArray P (weights b) i j) := by
  obtain ⟨J,_,Q,b,hg,he⟩ := g
  have hw (i j : J) : IsAlgebraic ℚ (weights b i j : ℂ) := by
    obtain ⟨q,hq⟩ := weights_rational b i j
    rw [hq,Complex.ofReal_ratCast]
    exact isAlgebraic_algebraMap q
  obtain ⟨k,h₁,h₂,h₃⟩ := ((diagonal_sub hg).and ((entry_graph Q hw).and (entry_cone h he))).exists
  refine ⟨J,inferInstance,fun i => entry k (Q i),b,h₁,h₂ ▸ h₃,?_⟩
  rw [← h₂]
  exact entry_alg _ _

end Holant.Specialization
