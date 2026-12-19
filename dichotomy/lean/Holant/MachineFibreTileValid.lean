import Holant.MachineRegisterSolve
import Holant.ChannelFlagTileReduction

/-! One certified registered factor per reduced tile proves all of the
solver's anchor tests. The solver may use any nonzero coefficient as its
anchor, and the product of the pure entries is absorbed as a scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle.Chart Oracle.Chart.Weyl
open Channel.Filtration.Rigid
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Fibre K} {d w : ℕ}

structure LocalFactor (B : Fibre K) (Ω : Type) [Field Ω] [Algebra K Ω] (v : Fin B.reg.v) where
  registered : State B.reg.p B.reg.D v → Ω
  pure : Pieces.Matrices Ω (B.A v) (B.H v)
  factor : Pieces.Factor (algebraMap K Ω) (B.data v) registered pure
  tested : Tested (resolution B.reg.p (B.reg.change (algebraMap K Ω)) v) registered

theorem LocalFactor.tested_anchor {v : Fin B.reg.v} (h : LocalFactor B Ω v) (z : B.Key v)
    (live : Pieces.head (B.data v) z ≠ 0) :
    Tested (resolution B.reg.p (B.reg.change (algebraMap K Ω)) v)
      ((algebraMap K Ω) ∘ Pieces.main (B.data v) z) := by
  let c := ∏ j, h.pure j (z.2.2 j) (z.2.1 j)
  have head : (algebraMap K Ω) (Pieces.head (B.data v) z) = h.registered z.1 * c :=
    h.factor z.1 z.2.1 z.2.2
  have nz := (map_ne_zero (algebraMap K Ω)).mpr live
  have hc : c ≠ 0 := right_ne_zero_of_mul (head ▸ nz)
  have fun_eq : (algebraMap K Ω) ∘ Pieces.main (B.data v) z = c • h.registered :=
    funext fun r => (h.factor r z.2.1 z.2.2).trans (mul_comm _ _)
  rw [fun_eq]
  exact h.tested.scale hc

theorem valid_of_localFactors (bounds : B.Bounded d w)
    (size : ∀ e, Fintype.card (B.reg.I e) = Fintype.card (B.reg.D e) ^ 2)
    (cut : ∀ e, Cut (B.reg.Q e))
    (app : ∀ e, Applicable (Fintype.card (B.reg.D e)) (B.reg.change (algebraMap K Ω) e))
    (active : ∀ i, ∃ z, Pieces.head (B.data i) z ≠ 0)
    (factor : ∀ v, LocalFactor B Ω v) : B.Valid d w Ω := by
  refine ⟨bounds,active,fun v => ⟨_,_,(factor v).factor⟩,fun z hz => ?_⟩
  exact ⟨bounds.width,bounds.short,size,cut,app,fun v => (factor v).tested_anchor (z v) (hz v),hz⟩

open Channel.Filtration.Physical

variable {O L R D : Type} [CommRing O] [Field L] [Fintype R] [DecidableEq R] [DecidableEq D]
  {E : R → Channel.Filtration.Controlled.Format D} {A : Fine E} {P : Tile A L}
  {φ : O →+* L} {ρ : O →+* Ω} {s : R → Bool} {h g : Channel.Filtration.Local.Data O R D}

/-- Reindex the descended physical tile into the recovered incidence
coordinates of the numerical register and pure-pair tables. -/
def LocalFactor.of_tile {v : Fin B.reg.v} (t : P.Reduction φ ρ s h g)
    (registers : State B.reg.p B.reg.D v ≃ Word P.Reg)
    (pairs : Fin (B.m v) ≃ P.L)
    (src : ∀ j, B.A v j ≃ P.Src (pairs j)) (dst : ∀ j, B.H v j ≃ P.Dst (pairs j))
    (table : ∀ r x y, (algebraMap K Ω) (B.data v r x y) = ρ (P.table s h (registers r)
      (Equiv.piCongrLeft P.Src pairs (fun j => src j (x j)))
      (Equiv.piCongrLeft P.Dst pairs (fun j => dst j (y j)))))
    (tested : Tested (resolution B.reg.p (B.reg.change (algebraMap K Ω)) v) (t.f ∘ registers)) :
    LocalFactor B Ω v := by
  refine ⟨t.f ∘ registers, (fun j => (t.M (pairs j)).val.submatrix (dst j) (src j)),?_,tested⟩
  intro r x y
  let a := Equiv.piCongrLeft P.Src pairs (fun j => src j (x j))
  let b := Equiv.piCongrLeft P.Dst pairs (fun j => dst j (y j))
  rw [table r x y,t.primal (registers r) a b,Pieces.product,Pieces.product,Function.comp_apply]
  apply congrArg (t.f (registers r) * ·)
  symm
  apply Fintype.prod_equiv pairs
  intro i
  simp only [a,b,Equiv.piCongrLeft_apply_apply,Matrix.submatrix_apply]

open Holant.Pauli in
/-- Numerical factor readout and Pauli certification of the same reduced
tile. `cover` refers to the exact output projector packet on every
registered incidence, including its wiring orientation. -/
def LocalFactor.of_certified_tile {P : Tile A ℂ} {φ : O →+* ℂ} {v : Fin B.reg.v} {Γ : Fin (B.reg.r v) → Type}
    [∀ i, Fintype (Γ i)] [∀ i, AddCommGroup (Γ i)]
    (t : P.Reduction φ ρ s h g)
    (registers : State B.reg.p B.reg.D v ≃ Word P.Reg)
    (pairs : Fin (B.m v) ≃ P.L)
    (src : ∀ j, B.A v j ≃ P.Src (pairs j)) (dst : ∀ j, B.H v j ≃ P.Dst (pairs j))
    (table : ∀ r x y, (algebraMap K Ω) (B.data v r x y) = ρ (P.table s h (registers r)
      (Equiv.piCongrLeft P.Src pairs (fun j => src j (x j)))
      (Equiv.piCongrLeft P.Dst pairs (fun j => dst j (y j)))))
    (T : ∀ i, Pauli.Projective (Port B.reg.p B.reg.D v i) (Γ i))
    (faithful : Function.Injective φ) (units : ∀ z, ρ z ≠ 0 → IsUnit z)
    {U V : ∀ i, Channel.Op (Port B.reg.p B.reg.D v i)}
    {x y : State B.reg.p B.reg.D v → ℂ}
    (test : ProductTest (fun i => (T i).lineProjector) x y) (norm : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    {c c' : ℂ}
    (ket : P.f ∘ registers = c • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (dual : P.d ∘ registers = c' • (y ᵥ* Oracle.Chart.Weyl.kron V))
    {Q : ∀ i, Γ i → Relay.Label (Port B.reg.p B.reg.D v i) Ω}
    (source : ∀ i j, Relay.Source φ ρ (RingHom.id Ω) ((T i).changed (U i) (V i) j) (Q i j))
    (cover : ∀ i j, resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = 0 ∨
      ∃ k, resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = Q i k) :
    LocalFactor B Ω v := by
  have certificate := Pauli.Projective.residue_tile t T faithful units registers test norm uv vu ket dual source cover
  exact LocalFactor.of_tile t registers pairs src dst table ⟨_,certificate.1,certificate.2⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
