import Holant.ScalarRegisteredBookTest
import Holant.MachineRegisterSlice
import Holant.ChannelFlagSurveyReduction
import Holant.ChannelFlagRetainedAxis

/-! Transfer the local product test to the measured retained row.
The full book pairing is nonzero. Separating its pure letters therefore
provides a live column without requiring any normalized pure dual. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Physical (Input)
open Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {v : V}
  (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)
  (J : W.Registering) (H : Holant.Pauli.Physical S) (avail : ∀ v,Available (N.P v) S (f v))
  {k : Type} [Field k] (ν : Descent.Place k)

local notation "r₀" => (W.compatibleSet f v a.val T.ready)
local notation "s₀" => (W.retainedAt f v a.val)
local notation "row₀" => (W.Row v a.val)

omit [DecidableEq D] in
private theorem retained_conjugate (c : ℂ) :
    ∃ b : ℂ,star (c • residualRow a T) =
      b • (((r₀).mass T.Q • star ((r₀).registered T.Q T.z)) ᵥ*
        Oracle.Chart.Weyl.kron (fun i : (s₀) => (rowFrame F v a.val i.val).valᴴ)) := by
  have nz : (r₀).mass T.Q ≠ 0 := by
    intro zero
    have norm := (r₀).norm T.Q T.nz
    rw [zero,zero_smul,zero_dotProduct] at norm
    exact zero_ne_one norm
  refine ⟨star c * ((r₀).mass T.Q)⁻¹,?_⟩
  rw [star_smul,residualRow,Matrix.star_mulVec,Ready.Retained.sliceFrame,Change.kron_star]
  rw [Matrix.smul_vecMul,smul_smul,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  rfl

theorem retained_residue_test
    (reg : Slice (row₀) (s₀) → ν.A)
    (whole dual : Config (row₀) → ν.A)
    (M : ∀ p : T.ready.LeftOut (s₀),Matrix ((row₀) p.val.val.1) ((row₀) p.val.val.2) ν.A)
    (shape : ∃ c : ℂ,c ≠ 0 ∧ ν.A.subtype ∘ reg = c • residualRow a T)
    (factor : ∀ z,whole z = reg (fun i => z i.val) *
      ∏ p : T.ready.LeftOut (s₀),M p (z p.val.val.1) (z p.val.val.2))
    (conjugate : ∀ z,ν.A.subtype (dual z) = star (ν.A.subtype (whole z)))
    (mass : ν.reduce (∑ z,dual z * whole z) ≠ 0)
    (Q : ∀ i : (s₀),Fin (siteBasis J H avail v a.val i).n → Relay.Label ((row₀) i.val) k)
    (source : ∀ i j,Relay.Source ν.A.subtype ν.reduce (RingHom.id k)
      (retainedProjector (F:=F) a J H avail i j) (Q i j)) :
    Tested Q (ν.reduce ∘ reg) := by
  let _ : ∀ i : (s₀),AddCommGroup (Fin (siteBasis J H avail v a.val i).n) :=
    fun i => (siteBasis J H avail v a.val i).group
  let Y := ∀ p : T.ready.LeftOut (s₀),T.ready.Joint p.val
  let e := (r₀).letters.trans (Equiv.prodComm _ _)
  let row (j : Y) (u : Slice (row₀) (s₀)) := whole (e.symm (j,u))
  let partner (j : Y) (u : Slice (row₀) (s₀)) := dual (e.symm (j,u))
  let pure (j : Y) := ∏ p,M p (j p).1 (j p).2
  have paired : (∑ j,partner j ⬝ᵥ row j) = ∑ z,dual z * whole z := by
    let g (z : Y × Slice (row₀) (s₀)) := dual (e.symm z) * whole (e.symm z)
    exact (Fintype.sum_prod_type g).symm.trans (e.symm.sum_comp (fun z => dual z * whole z))
  have coeff (j : Y) (u : Slice (row₀) (s₀)) : row j u = reg u * pure j := by
    have all (z : Config (row₀)) :
        whole z = reg ((r₀).letters z).1 * pure ((r₀).letters z).2 := factor z
    have read := all ((r₀).letters.symm (u,j))
    rw [Equiv.apply_symm_apply] at read
    exact read
  obtain ⟨c,_,hc⟩ := shape
  have form (j : Y) : ν.A.subtype ∘ row j = (ν.A.subtype (pure j) * c) • residualRow a T := by
    rw [← smul_smul,← hc]
    funext u
    simp only [Function.comp_apply,coeff,map_mul,Pi.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  have dualForm (j : Y) : ν.A.subtype ∘ partner j = star (ν.A.subtype ∘ row j) :=
    funext fun u => conjugate (e.symm (j,u))
  apply Projective.residue_slice (D:=fun i : (s₀) => (row₀) i.val)
    (G:=fun i : (s₀) => Fin (siteBasis J H avail v a.val i).n)
    (fun i => (siteBasis J H avail v a.val i).T) ν.A.subtype_injective
    (Channel.Filtration.Physical.all_units ν) row partner
    (by rw [paired]; exact mass) (least_test J H avail v a.val T.Q T.nz) ((r₀).norm T.Q T.nz)
    (fun i => rot_right (rowFrame F v a.val i.val)) (fun i => rot_left (rowFrame F v a.val i.val))
    (fun j => ⟨_,form j⟩) _ source
  · intro j
    refine ⟨ν.reduce (pure j),?_⟩
    funext u
    simp only [Function.comp_apply,coeff,map_mul,Pi.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  · intro j
    rw [dualForm,form]
    exact retained_conjugate a T _

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
