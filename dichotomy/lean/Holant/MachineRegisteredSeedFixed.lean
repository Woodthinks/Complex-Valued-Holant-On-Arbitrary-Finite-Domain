import Holant.MachineFibreSeedBond
import Holant.MachineRegisteredSeedPadding
import Holant.MachineRegisteredSeedDescent

/-! The numerical ket in every intrinsic trial uses only entries from
the already fixed joint coordinate field. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance seedFixedAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape)

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (SeedBranch.Input heads joint t)
local notation "r" => (fun q : Y => q.val.val)
local notation "root" => (fun q : Y => q.val.val.val.origin)
local notation "site" => (fun q : Y => ((S (root q)).formalIncidence q.val.val.val.start).1)
local notation "source" => (fun q : Y => code q.val.val.val)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S))


variable (first₀ : SeedBranch.Input heads joint t)
  {J₀ : X → Type} [∀ x,Field (J₀ x)] [∀ x,Fintype (J₀ x)]
  [∀ x,Algebra (K x) (J₀ x)] [∀ x,Algebra (J₀ x) (J x)]
  [∀ x,IsScalarTower (K x) (J₀ x) (J x)]
  (fixed : joint.FixedOver (fun w => Fintype.card (J₀ w.1)))

include fixed

omit [(x : X) → Fintype (J x)] in
theorem nativeKet_fixed (word₀ : Config (D := D) t) :
    nativeKet heads joint t first₀ word₀ ^ Fintype.card (J₀ (root first₀)) = nativeKet heads joint t first₀ word₀ := by
  let φ := System.frob (J₀ (root first₀)) (J (root first₀))
  change φ (nativeKet heads joint t first₀ word₀) = _
  unfold nativeKet Data.terminalPortNativeKet Data.terminalPortSectorTable
  rw [map_sum]
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [map_mul,map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    let w : Data.HeadRequest S := ⟨root first₀,edge (S (root first₀)).pin (site first₀) i⟩
    let a := first₀.val.val.val.labels i
    let digit := letters heads joint t first₀ word₀ i
    split
    · exact fixed.paddedU joint w a (row i) digit Fintype.card_pos
    · exact fixed.paddedV joint w a (row i) digit Fintype.card_pos
  · have algebra (u : K (root first₀)) :
        φ (algebraMap (K (root first₀)) (J (root first₀)) u) = algebraMap (K (root first₀)) (J (root first₀)) u := by
      rw [IsScalarTower.algebraMap_apply (K (root first₀)) (J₀ (root first₀)) (J (root first₀))]
      exact (FiniteField.frobeniusAlgHom (J₀ (root first₀)) (J (root first₀))).commutes _
    exact algebra _

omit [(x : X) → Fintype (J x)] in
theorem nativeKet_lift_fixed (word₀ : Config (D := D) t) :
    (θ (root first₀) (nativeKet heads joint t first₀ word₀)) ^ Fintype.card (J₀ (root first₀)) =
      θ (root first₀) (nativeKet heads joint t first₀ word₀) := by
  rw [← map_pow,nativeKet_fixed heads joint t first₀ fixed word₀]

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
