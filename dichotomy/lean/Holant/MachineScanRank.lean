import Holant.MachineScanSpectrum
import Holant.MachineScanTransfer
import Holant.ClassicalNames

/-!
# Projected supports survive reduction

The rank of each distinct projection is a positive integer smaller
than the characteristic. Its trace gives a direct nonvanishing test.
Repeated labels and the zero projection remain distinguishable.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Pauli.Conditional
open scoped MatrixOrder ComplexOrder Classical

variable {A B I J K O : Type} [CommRing O] [Field K] [Fintype A] [Fintype B]
  (φ : O →+* ℂ) (ρ : O →+* K) (hi : Function.Injective φ)
  {E : I → Matrix A A O} {M : J → Matrix A A O} {P : Matrix A A O}


include hi in
theorem trace_live {p : ℕ} [CharP K p] (hp : Fintype.card A < p)
    (h : Sectors (fun i => φ.mapMatrix (E i))) (i : I) : ρ.mapMatrix (E i) ≠ 0 := by
  have v : Corners.Projection ⊤ (φ.mapMatrix (E i)) := ⟨trivial,h.adj i,h.idem i⟩
  let r := (φ.mapMatrix (E i)).rank
  have le : r < p := (Matrix.rank_le_card_width _).trans_lt hp
  have nz : r ≠ 0 := by
    intro a
    have b := v.trace_eq_rank
    rw [show (φ.mapMatrix (E i)).rank = 0 from a,Nat.cast_zero] at b
    exact h.live i (v.positive.trace_eq_zero_iff.mp b)
  have eq : trace (E i) = (r : O) := by
    apply hi
    rw [map_natCast]
    rw [Matrix.trace,map_sum]
    exact v.trace_eq_rank
  intro z
  have s := congrArg Matrix.trace z
  have t : ρ (trace (E i)) = (0 : K) := by
    rw [Matrix.trace_zero] at s
    rw [Matrix.trace,map_sum]
    exact s
  rw [eq,map_natCast] at t
  exact le.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((CharP.cast_eq_zero_iff K p r).mp t))

include hi in
theorem reduce_cut {p : ℕ} [CharP K p] (hp : Fintype.card A < p)
    (h : Sectors (fun i => φ.mapMatrix (E i))) : Cut (fun i => ρ.mapMatrix (E i)) := by
  refine ⟨fun i => ?_,fun i j ne => ?_,trace_live φ ρ hi hp h⟩
  · have z : E i * E i = E i := same φ hi (by rw [Matrix.map_mul]; exact h.idem i)
    rw [← map_mul,z]
  have z : E i * E j = 0 := same φ hi (by
    rw [Matrix.map_mul,Matrix.map_zero _ (map_zero _)]
    exact h.orth i j ne)
  rw [← map_mul,z,map_zero]

include hi in
theorem reduce_scan [Fintype I] {p : ℕ} [CharP K p] (hp : Fintype.card A < p)
    {F : J → Matrix A B K}
    (h : Sectors (fun i => φ.mapMatrix (E i)))
    (u : (∑ i, φ.mapMatrix (E i)) = φ.mapMatrix P)
    (hs : ∀ j, Range (F j) (ρ.mapMatrix (M j)))
    (a : ∀ j, φ.mapMatrix (M j) = 0 ∨ ∃ i, φ.mapMatrix (M j) = φ.mapMatrix (E i))
    (b : ∀ i, ∃ j, φ.mapMatrix (E i) = φ.mapMatrix (M j)) :
    Scan F (ρ.mapMatrix P) (fun j => ρ.mapMatrix (M j)) := by
  have total : (∑ i, E i) = P := same φ hi (by rw [← map_sum] at u; exact u)
  apply Scan.of_cut _ (reduce_cut φ ρ hi hp h) hs
  · intro j
    rcases a j with m|⟨i,g⟩
    · exact .inl (by rw [show M j = 0 from same φ hi
        ((show (M j).map φ = 0 from m).trans (Matrix.map_zero _ (map_zero φ)).symm),map_zero])
    exact .inr ⟨i,by rw [show M j = E i from same φ hi g]⟩
  · intro i
    obtain ⟨j,z⟩ := b i
    exact ⟨j,by rw [show E i = M j from same φ hi z]⟩
  rw [← map_sum,total]

end Holant.Oracle.Chart.Images
