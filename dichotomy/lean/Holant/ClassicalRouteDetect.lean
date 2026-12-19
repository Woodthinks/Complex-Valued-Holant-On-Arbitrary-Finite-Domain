import Holant.ClassicalRouteCorners
import Holant.ClassicalRouteIntegral

/-!
# Residue moments of closed routes

The same power works for every reachable terminal key, including
keys in smaller blocks of the ambient matrix algebra. Integral
entries of the partial trace yield an integral scalar whose complex
and residue readings are the corresponding moments.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {X I J O K : Type} [Field K] [Fintype X] [DecidableEq X] [CommRing O]

theorem detects [Finite K] [Fintype I] (A : I → MapOn X K) (u v : I → J)
    (E : J → Matrix X X K) (he : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∀ i, ∃ M p, Step (E (u i)) (E (v i)) M (A i) p) :
    ∃ m : ℕ, 0 < m ∧ ∀ i,
      gate m (A i) ≠ 0 ↔ u i = v i ∧ partialTrace (A i) ≠ 0 := by
  have h (i : I) (hn : partialTrace (A i) ≠ 0) : u i = v i := by
    obtain ⟨_,_,t⟩ := hs i
    by_contra g
    exact hn (partial_mismatch t (he _ _ (Ne.symm g)))
  have k (i : I) (hn : partialTrace (A i) ≠ 0) : Corner (partialTrace (A i)) := by
    obtain ⟨_,_,t⟩ := hs i
    rw [h i hn] at t
    exact partial_corner t hn
  obtain ⟨m,hm,hg⟩ := common_corner (fun i => partialTrace (A i)) k
  exact ⟨m,hm,fun i => (hg i).trans ⟨fun g => ⟨h i g,g⟩,And.right⟩⟩

def moment (m : ℕ) (A : MapOn X O) : O :=
  trace ((Matrix.of fun i j : X => ∑ k, A (k,i) (k,j)) ^ m)

theorem moment_map (ρ : O →+* K) (m : ℕ) (A : MapOn X O) :
    ρ (moment m A) = gate m (A.map ρ) := by
  have he : (Matrix.of fun i j : X => ∑ k, A (k,i) (k,j)).map ρ =
      partialTrace (A.map ρ) := by
    ext i j
    simp only [partialTrace,Matrix.of_apply,Matrix.map_apply,map_sum]
  rw [moment,gate,AddMonoidHom.map_trace,Matrix.map_pow,he]

theorem Rel.moment_lift {φ : O →+* ℂ} {ρ : O →+* K} {a : Coordinates X ℂ}
    {M : Map X X} {R : MapOn X K} (h : Rel φ ρ a a M R) (m : ℕ) :
    ∃ z : O, φ z = gate m M ∧ ρ z = gate m R := by
  obtain ⟨A,ha,rfl⟩ := h
  refine ⟨moment m A,?_,moment_map _ _ _⟩
  rw [moment_map,ha,Coordinates.moment]

end Route

end Holant.Pauli

