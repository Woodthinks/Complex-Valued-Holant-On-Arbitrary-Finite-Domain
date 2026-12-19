import Holant.ChannelFlagRegisteredOpposite
import Holant.MachineWeylFrameHEq
import Holant.ScalarCoverKeptHead
import Holant.ScalarCoverFrames
import Holant.ScalarCoverSplitData

/-! The numbered retained axis on a compatible cover reads the actual
local register. On the opposite end of a wire it uses the transpose of
the calibrated head register in the same numbered carrier. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied s.Selection f v)
  (h : ∀ q e, (P.viewed.branchNetwork f).label e true
    (x (edge e q) ((P.viewed.branchNetwork f).site e true)) =
      (P.viewed.branchNetwork f).label e false (x q ((P.viewed.branchNetwork f).site e false)))
  (avail : ∀ v, Assembly.Available (d.sites.P v) d.pool (f v))

abbrev coverHead (e : P.viewed.KeptWire edge x) := P.viewed.axisHeadPoint x e.val

abbrev coverHeadWitness (e : P.viewed.KeptWire edge x) : s.Selection.witnessed (P.coverHead edge x e) :=
  P.viewed.kept_head_witness edge x h d.aligned d.valid avail e

abbrev coverLocal (u : Ω × W) (i : Plan.Viewed.retained x u) := s.Selection.point u.2 (x u.1 u.2).val i.val

abbrev coverLocalWitness (u : Ω × W) (i : Plan.Viewed.retained x u) : s.Selection.witnessed (coverLocal x u i) :=
  (s.Selection.keep_iff u.2 (x u.1 u.2).val i.val).mp (s.Selection.contains f d.valid avail u.2 (x u.1 u.2).val i.property)

theorem cover_register_reindex (u : Ω × W) (i : Plan.Viewed.retained x u)
    (e : P.viewed.KeptWire edge x) (he : e = P.viewed.keptWireAt edge x h d.aligned u i)
    (p : SpaceAt (coverLocal x u i) ≃ SpaceAt (P.coverHead edge x e))
    (hp : ∀ z, HEq (p z) z) :
    let loc := coverLocal x u i
    let hl := coverLocalWitness x avail u i
    let head := P.coverHead edge x e
    let hh := P.coverHeadWitness edge x h avail e
    let Q := P.rowRegister loc hl
    let R := P.rowRegister head hh
    let T := if (P.viewed.axisPin edge ⟨u,i.val⟩).2 then Oracle.Chart.Weyl.opposite R else R
    ∀ j, ∃ k, Q k = (T j).submatrix (p.prodCongr p) (p.prodCongr p) := by
  subst e
  intro loc hl head hh Q R T
  have hn := P.register_count_reindex p hl hh
  have hEnds := P.viewed.kept_axis_incidence edge x h d.aligned u i
  change (if (P.viewed.axisPin edge ⟨u,i.val⟩).2 then
    ∃ U : Matrix (SpaceAt head) (SpaceAt loc) ℂ, s.Selection.Wire head loc U
    else loc = head) at hEnds
  by_cases ht : (P.viewed.axisPin edge ⟨u,i.val⟩).2 = true
  · rw [ite_eq_left ht] at hEnds
    obtain ⟨U,g⟩ := hEnds
    have hreg : HEq Q (Oracle.Chart.Weyl.opposite R) := P.rowRegister_along_wire g hh
    have hT : T = Oracle.Chart.Weyl.opposite R := ite_eq_left ht
    rw [hT]
    exact reframe_fin_register p hp hn hreg
  rw [ite_eq_right ht] at hEnds
  have hreg : HEq Q R := by
    have eq (a b : s.Selection.Point) (ha : s.Selection.witnessed a) (hb : s.Selection.witnessed b)
        (h : a = b) : HEq (P.rowRegister a ha) (P.rowRegister b hb) := by subst b; rfl
    exact eq loc head hl hh hEnds
  have hT : T = R := ite_eq_right ht
  rw [hT]
  exact reframe_fin_register p hp hn hreg

theorem cover_register_fit (u : Ω × W) (i : Plan.Viewed.retained x u) :
    let e := P.viewed.keptWireAt edge x h d.aligned u i
    let loc := coverLocal x u i
    let hl := coverLocalWitness x avail u i
    let head := P.coverHead edge x e
    let hh := P.coverHeadWitness edge x h avail e
    let p := P.viewed.axisRead edge x h u i.val
    let Q := P.rowRegister loc hl
    let R := P.rowRegister head hh
    let T := if (P.viewed.axisPin edge ⟨u,i.val⟩).2 then Oracle.Chart.Weyl.opposite R else R
    ∀ j, ∃ k, Q k = (T j).submatrix (p.prodCongr p) (p.prodCongr p) :=
  P.cover_register_reindex edge x h avail u i _ rfl _ (P.viewed.axisRead_heq edge x h u i.val)

end Holant.Many.Restart.EmpiricalScan.Placed
