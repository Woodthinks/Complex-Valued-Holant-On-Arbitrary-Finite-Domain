import Holant.MachineScanLocal
import Holant.MachineScanComparisons
import Holant.MachineScanCertificate

/-! Equivariance and descent for a single slot query. A basis on the
full array and one on the selected incidence may be chosen independently,
subject to a product decomposition at that incidence. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Algebra K Ω] {π : Place Ω} {x : X → ℂ} {y : Y → K}
  {u : BasisMap X Y Ω} {a : BasisMap A B Ω}
  {w : X ≃ A × Z} {w' : Y ≃ B × R}

structure LocalView (π : Place Ω) (x : X → ℂ) (y : Y → K)
    (u : BasisMap X Y Ω) (a : BasisMap A B Ω) (w : X ≃ A × Z) (w' : Y ≃ B × R) where
  primal : X → π.A
  dual : X → π.A
  primal_eq : π.A.subtype ∘ primal = x
  dual_eq : π.A.subtype ∘ dual = star x
  scale : Ω
  live : scale ≠ 0
  value : algebraMap K Ω ∘ y = scale • (u.u *ᵥ (π.reduce ∘ primal))
  other : BasisMap Z R Ω
  split : u.u.submatrix w'.symm w.symm = a.u ⊗ₖ other.u

namespace LocalView
variable {P : Channel.Op A} {P' : Matrix B B K}
  {Q T U : Channel.Op (X × X)}
  {Q' T' U' : Matrix (Y × Y) (Y × Y) K}
  {d : ℕ} (g : LocalView π x y u a w w')

theorem cut {F G : Channel.Op (A × A)}
    (hp : a.Holds π (algebraMap K Ω) P P')
    (hq : (u.pair u).Holds π (algebraMap K Ω) Q Q')
    (ht : (u.pair u).Holds π (algebraMap K Ω) T T')
    (hu : (u.pair u).Holds π (algebraMap K Ω) U U')
    (observe : ∀ L C M N, Along π P L → Along π Q C → Along π T M → Along π U N →
      ∃ D, Observed d (Purify.array w C M N (π.reduce ∘ g.primal)) L D ∧
        Along π F D ∧ Along π G (D * D)) :
    ∃ D : Matrix (B × B) (B × B) K,
      Observed d (Purify.array w' Q' T' U' y) P' D ∧
      (a.pair a).Holds π (algebraMap K Ω) F D ∧
      (a.pair a).Holds π (algebraMap K Ω) G (D * D) := by
  obtain ⟨L,l,p⟩ := hp
  obtain ⟨C,c,q⟩ := hq
  obtain ⟨M,m,t⟩ := ht
  obtain ⟨N,n,z⟩ := hu
  obtain ⟨D,o,f,r⟩ := observe L C M N l c m n
  have b : Observed d ((Purify.array w' Q' T' U' y).map (algebraMap K Ω))
      (P'.map (algebraMap K Ω)) ((a.pair a).push D) := by
    rw [Purify.array_map,p,q,t,z,g.value]
    exact Purify.transport o u.uv u.vu a.uv a.vu g.other.vu g.split
      ((u.pair u).push_u C) ((u.pair u).push_u M) ((u.pair u).push_u N) g.live
  obtain ⟨V,h,e⟩ := b.descend
  exact ⟨V,h,⟨D,f,e⟩,D*D,r,by rw [Matrix.map_mul,e,BasisMap.push_mul]⟩

end LocalView
end Holant.Oracle.Chart.Transfer
