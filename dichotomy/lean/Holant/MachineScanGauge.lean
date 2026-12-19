import Holant.MachineScanStrict
import Holant.MachineScanMore
import Holant.MachineScanTransport
import Holant.MachineScanSupports

/-! Gauge coordinates at the residue place. The source and target may
have different index types. Projection and exchange matrices pass to
the machine as matrices over the computational field. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

structure BasisMap (X Y Ω : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Field Ω] where
  u : Matrix Y X Ω
  v : Matrix X Y Ω
  uv : u * v = 1
  vu : v * u = 1

namespace BasisMap

variable (a : BasisMap X Y Ω)

def pair (b : BasisMap Z R Ω) : BasisMap (X × Z) (Y × R) Ω where
  u := a.u ⊗ₖ b.u
  v := a.v ⊗ₖ b.v
  uv := by rw [← Matrix.mul_kronecker_mul,a.uv,b.uv,Matrix.one_kronecker_one]
  vu := by rw [← Matrix.mul_kronecker_mul,a.vu,b.vu,Matrix.one_kronecker_one]

def dual : BasisMap X Y Ω where
  u := a.vᵀ
  v := a.uᵀ
  uv := by rw [← Matrix.transpose_mul,a.uv,Matrix.transpose_one]
  vu := by rw [← Matrix.transpose_mul,a.vu,Matrix.transpose_one]

def push (M : Matrix X X Ω) := a.u * M * a.v

theorem push_mul (M N : Matrix X X Ω) :
    a.push (M * N) = a.push M * a.push N := (combine a.vu M N).symm

theorem push_u (M : Matrix X X Ω) : a.push M * a.u = a.u * M := by
  rw [push,Matrix.mul_assoc,a.vu,Matrix.mul_one]

theorem push_injective : Function.Injective a.push := by
  intro M N h
  apply_fun (fun T => a.v * T * a.u) at h
  simpa only [push,cancel a.vu] using h

theorem push_zero : a.push 0 = 0 := by simp [push]

theorem push_sum [Fintype I] (M : I → Matrix X X Ω) :
    a.push (∑ i, M i) = ∑ i, a.push (M i) := by
  rw [push,Matrix.mul_sum,Matrix.sum_mul]
  rfl

theorem push_copy [Fintype I] (E : I → Matrix X X Ω) :
    (a.pair a).push (Cut.copy E) = Cut.copy (fun i => a.push (E i)) := by
  rw [Cut.copy,push_sum,Cut.copy]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [push,pair,← Matrix.mul_kronecker_mul]

theorem push_cut {E : I → Matrix X X Ω} (g : Cut E) :
    Cut (fun i => a.push (E i)) := by
  refine ⟨fun i => by rw [← push_mul,g.idem],fun i j ne => ?_,fun i h => ?_⟩
  · rw [← push_mul,g.orth i j ne,push_zero]
  exact g.live i (a.push_injective (h.trans a.push_zero.symm))

theorem push_listing {Q : J → Matrix X X Ω} {E : I → Matrix X X Ω}
    (g : Images.Enumerates Q E) :
    Images.Enumerates (fun j => a.push (Q j)) (fun i => a.push (E i)) := by
  refine ⟨a.push_cut g.cut,fun j => ?_,fun i => (g.all i).imp fun _ h => congrArg a.push h⟩
  exact (g.every j).imp (fun e => (congrArg a.push e).trans a.push_zero)
    (fun ex => ex.imp fun _ h => congrArg a.push h)

def Holds (π : Place Ω) (ρ : K →+* Ω) (M : Channel.Op X) (N : Matrix Y Y K) :=
  ∃ T, Along π M T ∧ N.map ρ = a.push T

variable {a} {π : Place Ω} {ρ : K →+* Ω} {M M' : Channel.Op X} {N N' : Matrix Y Y K}

theorem Holds.mul (h : a.Holds π ρ M N) (g : a.Holds π ρ M' N') :
    a.Holds π ρ (M * M') (N * N') := by
  obtain ⟨T,r,e⟩ := h
  obtain ⟨S,q,k⟩ := g
  exact ⟨T * S,r.mul q,by rw [Matrix.map_mul,e,k,push_mul]⟩

theorem Holds.transpose (h : a.Holds π ρ M N) : a.dual.Holds π ρ Mᵀ Nᵀ := by
  obtain ⟨T,⟨L,rfl,rfl⟩,e⟩ := h
  refine ⟨_,⟨Lᵀ,rfl,rfl⟩,?_⟩
  change (N.map ρ)ᵀ = a.vᵀ * (L.map π.reduce)ᵀ * a.uᵀ
  rw [e,push,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc]

theorem Holds.unique (h : a.Holds π ρ M N) (g : a.Holds π ρ M N') : N = N' := by
  obtain ⟨T,r,e⟩ := h
  obtain ⟨S,q,k⟩ := g
  exact Matrix.ext fun i j => ρ.injective (congrFun (congrFun
    (e.trans ((congrArg a.push (Images.same_value r q)).trans k.symm)) i) j)

end BasisMap
end Holant.Oracle.Chart.Transfer
