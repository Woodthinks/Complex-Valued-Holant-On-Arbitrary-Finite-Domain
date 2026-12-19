import Holant.ClassicalRouteFaithful
import Holant.ClassicalResidueRestriction
import Holant.MachineScanGauge

/-! The numerical frame can be compared with the integral model in a
larger field. The transfer comparison uses the pairing there, while a
closed route has integral moments in the computing field itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Route
open Matrix ClassicalSum ClassicalSum.Cycle ClassicalSum.Family
open scoped Classical

variable {O K L : Type} [CommRing O] [Field K] [Field L] {d : ℕ}

abbrev CoordinatePair (d : ℕ) (L : Type) [Field L] :=
  Coordinates (Fin d) ℂ × Coordinates (Fin d) L

def InFrames (φ : O →+* ℂ) (ρ : O →+* L) (j : K →+* L)
    (a b : CoordinatePair d L) (M : Map (Fin d) (Fin d)) (R : Oracle.Transfer.Box d K) : Prop :=
  ∃ A : MapOn (Fin d) O, A.map φ = a.1.reframe b.1 M ∧
    A.map ρ = a.2.reframe b.2 (R.map j)

namespace Coordinates
variable {X : Type} [Fintype X] [DecidableEq X]

def inverseFrame (a : Coordinates X L) : Coordinates X L :=
  ⟨a.V,a.U,a.vu,a.uv⟩

theorem undo_reframe (a b : Coordinates X L) (T : MapOn X L) :
    a.inverseFrame.reframe b.inverseFrame (a.reframe b T) = T :=
  a.cancel b T

end Coordinates

theorem InFrames.of_reduction {v : Descent.Place L} {j : K →+* L}
    {a b : Coordinates (Fin d) ℂ} {s t : Coordinates (Fin d) L}
    {M : Map (Fin d) (Fin d)} {R : Oracle.Transfer.Box d K} {T : MapOn (Fin d) L}
    (h : Oracle.Chart.Transfer.Along v (a.reframe b M) T)
    (eq : R.map j = s.reframe t T) :
    InFrames v.A.subtype v.reduce j (a,s.inverseFrame) (b,t.inverseFrame) M R := by
  obtain ⟨A,hA,hT⟩ := h
  exact ⟨A,hA,by rw [hT,eq]; exact (s.undo_reframe t T).symm⟩

private theorem pairing_map {X : Type} [Fintype X] (j : K →+* L) (R T : MapOn X K) :
    pairing (R.map j) (T.map j) = j (pairing R T) := by
  simp only [pairing,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,backwards,
    Matrix.of_apply,Matrix.map_apply,map_sum,map_mul]

def Comparison.ofFieldFrames (φ : O →+* ℂ) (ρ : O →+* L) (j : K →+* L)
    (hφ : Function.Injective φ) :
    Comparison (φ.comp (residueDomain ρ j).subtype) (residueRestrict ρ j) d where
  Pos := CoordinatePair d L
  reads := InFrames φ ρ j
  functional := by
    intro a b M R T h g
    obtain ⟨A,h₀,hA⟩ := h
    obtain ⟨B,g₀,hB⟩ := g
    have he : A = B := Matrix.ext fun x y => hφ (congrFun (congrFun (h₀.trans g₀.symm) x) y)
    subst B
    have hm := (a.2.injective b.2) (hA.symm.trans hB)
    exact Matrix.ext fun x y => j.injective (congrFun (congrFun hm x) y)
  multiply := by
    rintro a b c M N R T ⟨A,h₀,hA⟩ ⟨B,g₀,hB⟩
    exact ⟨A * B,by rw [Matrix.map_mul,h₀,g₀,Coordinates.multiply],
      by rw [Matrix.map_mul,hA,hB,Coordinates.multiply,Matrix.map_mul]⟩
  zero := by
    rintro a b M N R T ⟨A,h₀,hA⟩ ⟨B,g₀,hB⟩ h
    have hz : form A B = 0 := hφ (by rw [form_map,h₀,g₀,Coordinates.invariant,h,map_zero])
    apply j.injective
    rw [← pairing_map,← Coordinates.invariant a.2 b.2,← hA,← hB,← form_map,hz,map_zero,map_zero]
  moment := by
    rintro a M R ⟨A,h₀,hA⟩ m
    have he : ρ (Route.moment m A) = j (gate m R) := by
      rw [moment_map,hA,Coordinates.moment]
      exact (moment_map j m R).symm
    refine ⟨⟨Route.moment m A,⟨gate m R,he.symm⟩⟩,?_,?_⟩
    · change φ (Route.moment m A) = _
      rw [moment_map,h₀,Coordinates.moment]
    · apply j.injective
      rw [map_residueRestrict]
      exact he

end Holant.Pauli.Route
