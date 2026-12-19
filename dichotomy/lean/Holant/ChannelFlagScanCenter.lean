import Holant.ChannelFlagScanSlice
import Holant.ChannelFlagScanControl

/-!
# The center and exchange operations in a residue context
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

open Holant.Pauli
open scoped ComplexOrder MatrixOrder
variable {J : Type} [Fintype J]

open Holant.Pauli.MatchedSpace Holant.Pauli.Center
variable (M : Blocks X Y)

theorem map_equal {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : J → Op R X) :
    φ.mapMatrix (equal P) = equal (fun i => φ.mapMatrix (P i)) := by
  rw [equal,equal,map_sum]
  refine sum_congr rfl fun i _ => ?_
  ext ⟨x,y⟩ ⟨z,t⟩; simp

theorem into_generic (v : Place K) :
    Function.Injective (v.A.subtype.mapMatrix : Op v.A X →+* Op ℂ X) := by
  intro A B e
  exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M : Op ℂ X => M i j) e)

theorem At.blocks {P : J → Op ℂ X} (hi : ∀ i, P i * P i = P i)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) (he : At v (G.pair G) (equal P)) :
    ∀ i, At v G (P i) := by
  obtain ⟨T,ht,hs⟩ := he
  have ht' (i j) : equal P i j ∈ v.A := by rw [← ht]; exact (T i j).property
  have h (j x y) : P j x y ∈ v.A := by
    by_cases e : P j = 0
    · simp [e]
    exact integral_column _ _ (fun i k => ht' (x,i) (y,k)) e (section_eq hi ho x y j)
  let U (j : J) : Op v.A X := Matrix.of fun x y => ⟨P j x y,h j x y⟩
  have hu (j) : v.A.subtype.mapMatrix (U j) = P j := rfl
  have eq : T = equal U := by
    apply into_generic v
    rw [ht,map_equal]
    rfl
  have h₁ (i : J) : U i * U i = U i :=
    into_generic v (by rw [map_mul,hu,hi])
  have h₂ (i j : J) (e : i ≠ j) : U i * U j = 0 :=
    into_generic v (by rw [map_mul,hu,hu,ho i j e,map_zero])
  rw [eq,map_equal] at hs
  exact fun j => ⟨U j,hu j,stable_equal
    (fun i => by rw [← map_mul,h₁]) (fun i k hk => by rw [← map_mul,h₂ i k hk,map_zero]) hs j⟩

theorem center (h : At v (G.pair H) M.rho) (hs : Replay.cut (Good v) M) :
    ∀ j, At v G (block M j) :=
  At.blocks (P := block M) (block_diag M)
    (fun i j e => by rw [block_mul,ite_eq_right e]) (control_at M h hs)

theorem exchange (h : At v (G.pair H) M.rho) (hs : Replay.cut (Good v) M) :
    At v (G.pair G) (exchangeGate M) :=
  At.sum (fun i _ => partial_at M h hs i (center M h hs i))


end ReplayOp
end Holant.Channel.Filtration