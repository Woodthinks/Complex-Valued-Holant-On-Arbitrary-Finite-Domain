import Holant.ExplicitApplication
import Holant.SharedTheorem
import Holant.ScalarCoverRetainedResidue
import Holant.ScalarCoverIntegralPointFactor

/-! A single lifted book row suffices to test its retained factor. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 260000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Descent
open Channel.Filtration.Physical (Input)
open Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

private def matrixFamilyAt {U : Type} {I : U → Type} {A : (Σ u,I u) → Type}
    (m : ∀ p,A p) (u : U) (i : I u) : A ⟨u,i⟩ := m ⟨u,i⟩

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem lift_product {P Y K : Type} [Fintype P] [Field K] (ν : Place K)
    {whole r : Y → ν.A} {m : Y → P → ν.A} {g : Y → ℂ}
    (native : ∀ z,ν.A.subtype (whole z) = g z)
    (split : ∀ z,g z = ν.A.subtype (r z) * ∏ i,ν.A.subtype (m z i)) :
    ∀ z,whole z = r z * ∏ i,m z i := by
  intro z
  apply ν.A.subtype_injective
  rw [native,split,map_mul,map_prod]

variable (rows : IntegralRows ν book x T) (u : Ω × V)
  (J : W.Registering) (H : Holant.Pauli.Physical S)
  (avail : ∀ v,Available (N.P v) S (f v))
local notation "a₀" => x u.1 u.2
local notation "s₀" => W.retainedAt f u.2 (a₀).val
local notation "row₀" => W.Row u.2 (a₀).val

/- Apply the residue criterion directly to the recorded coefficients at the site. -/
set_option maxHeartbeats 1250000 in
shared_theorem lifted_row_test
    (whole dual : Config (row₀) → ν.A)
    (lift : ∀ z,ν.A.subtype (whole z) = (book u.2).g (a₀) z)
    (paired : ∀ z,ν.A.subtype (dual z) = star ((book u.2).g (a₀) z))
    (mass : ν.reduce (∑ z,dual z * whole z) ≠ 0)
    (Q : ∀ i : (s₀),Fin (siteBasis J H avail u.2 (a₀).val i).n → Relay.Label ((row₀) i.val) k)
    (source : ∀ i j,Relay.Source ν.A.subtype ν.reduce (RingHom.id k)
      (retainedProjector (F:=F) (a₀) J H avail i j) (Q i j)) :=
  show Tested Q (ν.reduce ∘ rows.val.reg u) from
    apply_raw% (retained_residue_test (a₀) (T u) J H avail ν)
      (rows.val.reg u) whole dual (matrixFamilyAt rows.val.pure u) (rows.property.1 u)
      (lift_product ν lift (rows.point_factor u))
      (fun z : Config (row₀) => (paired z).trans (congrArg star (lift z)).symm) mass Q source

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
