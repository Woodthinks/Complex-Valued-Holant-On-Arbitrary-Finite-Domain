import Holant.SpecializationRank
import Holant.CookTrace

/-! Specialization of strict interactions with possibly zero entries.
Zero entries remain zero, while the finitely many strict inequalities
are preserved by convergence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Holant.Interpolation Channel Channel.Mixing Channel.Register Rank Filter Matrix
open scoped Topology Kronecker
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {P : I → Op X} {W : Matrix I I ℝ} {R : Submonoid (Op (X × X))}

theorem real_positive {x : ℝ} (h : 0 < x) : ∀ᶠ k in along, 0 < real k x :=
  (tends_real x).eventually (lt_mem_nhds h)

theorem real_nonnegative {x : ℝ} (h : 0 ≤ x) : ∀ᶠ k in along, 0 ≤ real k x := by
  rcases h.eq_or_lt with h|h
  · rw [← h]
    exact real_zero.mono fun _ he => he.symm.le
  · exact (real_positive h).mono fun _ hp => hp.le

theorem strict_sub (h : StrictClassical W) :
    ∀ᶠ k in along, StrictClassical (W.map (real k)) := by
  obtain ⟨h₁,h₂,h₃,h₄,i,j,hn,hp⟩ := h
  have b (u v : I) : ∀ᶠ k in along, u ≠ v →
      (real k (W u v))^2 < real k (W u u) * real k (W v v) := by
    by_cases e : u = v
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    exact (Filter.Tendsto.eventually_lt ((tends_real (W u v)).pow 2)
      ((tends_real (W u u)).mul (tends_real (W v v))) (h₄ u v e)).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr (fun u => eventually_all.mpr
    (fun v => real_nonnegative (h₁ u v))),eventually_all.mpr (fun u => real_positive (h₃ u)),
    eventually_all.mpr (fun u => eventually_all.mpr (b u)),real_positive hp]
    with k h g t p
  exact ⟨h,fun u v => congrArg (real k) (h₂ u v),g,t,i,j,hn,p⟩

omit [DecidableEq X] in
theorem weighted_sub (P : I → Op X) (W : Matrix I I ℝ) :
    ∀ᶠ k in along, entry k (graphArray P W) =
      graphArray (fun i => entry k (P i)) (W.map (real k)) := by
  apply entry_eq
  intro a b
  simp only [graphArray,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Tracks.sum
  intro i
  apply Tracks.sum
  intro j
  exact Tracks.mul (sub_real (W i j)) ((Tracks.own _).mul (Tracks.own _))

theorem family_sub (h : Cook.Sector.Family P W) :
    ∀ᶠ k in along, Cook.Sector.Family (fun i => entry k (P i)) (W.map (real k)) := by
  have ort (i j : I) : ∀ᶠ k in along, i ≠ j → entry k (P i) * entry k (P j) = 0 := by
    filter_upwards [entry_mul (P i) (P j),entry_zero (I := X) (J := X)] with k hm hz
    exact fun ne => by rw [← hm,h.orth i j ne,hz]
  filter_upwards [eventually_all.mpr (fun i => entry_mul (P i) (P i)),
    eventually_all.mpr (fun i => eventually_all.mpr (ort i)),
    eventually_all.mpr (fun i => entry_ne (h.nonzero i)),entry_sum P,entry_one (I := X),
    strict_sub h.strict] with k hi ho hn hs hu ht
  exact ⟨fun i => by rw [← hi,h.idem],ho,hn,by rw [← hs,h.total,hu],ht⟩

theorem strict_endpoint (h : Common (Carr R)) (r : Register.Resolution P) (g : BlockGraph R P) :
    ∃ (Q : I → Op X) (V : Matrix I I ℝ) (B : Op (X × X)),
      Cook.Sector.Family Q V ∧ (∀ i j, IsAlgebraic ℚ (V i j : ℂ)) ∧
        Admitted R B (graphArray Q V) ∧ Alg B ∧ Alg (graphArray Q V) := by
  obtain ⟨B,W,hW,hu⟩ := g
  have hf : Cook.Sector.Family P W := ⟨r.idem,r.orth,r.nz,r.total,hW⟩
  obtain ⟨k,h₁,h₂,h₃⟩ :=
    ((family_sub hf).and ((weighted_sub P W).and (entry_admitted h hu))).exists
  refine ⟨_,_,_,h₁,fun i j => ?_,h₂ ▸ h₃,entry_alg _ _,?_⟩
  · exact IsAlgebraic.algHom inc (algebraic_real k (W i j))
  · rw [← h₂]
    exact entry_alg _ _

end Holant.Specialization
