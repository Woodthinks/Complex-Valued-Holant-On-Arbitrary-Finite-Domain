import Holant.MachineRegisteredSiteScope
import Holant.MachineRegisteredSiteTest

/-! A single scalar test per vertex. The arity bound controls the
length of its input list, independently of the network size. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet Many.Local Channel.Filtration.Physical
attribute [local instance] Pauli.Route.sumFintype

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Lines" => Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x
local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site Lines guide π limited


def siteInputs (i : Fin (S x).nodes.entries.length) : List (Panel).S.I :=
  (S x).siteScope d (Panel).batch.Slot ((S x).nodes.order.symm i)

omit [(x : X) → Fintype (J x)] in
theorem siteInputs_short {m : ℕ} (arity : ∀ v,Fintype.card ((S x).I v) ≤ m)
    (i : Fin (S x).nodes.entries.length) :
    (heads.siteInputs x bound width site guide π limited i).length ≤ m * (d+1) := by
  exact ((S x).siteScope_length d (Panel).batch.Slot ((S x).nodes.order.symm i)).trans_le
    (Nat.mul_le_mul_right _ (arity _))

variable (line : heads.PointOrder x) (κ : Type) [Field κ] (f : ∀ v,(ports (G x) v → D) → ℂ)

def siteValue (i : Fin (S x).nodes.entries.length) (y : (Panel).row) : κ :=
  if heads.pointSiteTest x pop bound f ((Panel).physical y) (heads.permuteRow x pop line ((Panel).lineRow y))
      ((S x).nodes.order.symm i) then 1 else 0

omit [(x : X) → Fintype (J x)] in
theorem siteValue_ne (i : Fin (S x).nodes.entries.length) (y : (Panel).row) :
    heads.siteValue x pop bound width site guide π limited line κ f i y ≠ 0 ↔
    heads.pointSiteTest x pop bound f ((Panel).physical y) (heads.permuteRow x pop line ((Panel).lineRow y))
      ((S x).nodes.order.symm i) := by
  unfold siteValue
  split <;> simp_all

omit [(x : X) → Fintype (J x)] in
theorem siteValue_depends (i : Fin (S x).nodes.entries.length) (y y' : (Panel).row)
    (same : ∀ j ∈ heads.siteInputs x bound width site guide π limited i,y j = y' j) :
    heads.siteValue x pop bound width site guide π limited line κ f i y =
      heads.siteValue x pop bound width site guide π limited line κ f i y' := by
  let v := (S x).nodes.order.symm i
  have scope := (S x).siteScope_in d (Panel).batch.Slot v
  have localEq := heads.pointSiteTest_local x pop bound f ((Panel).physical y) ((Panel).physical y')
    (heads.permuteRow x pop line ((Panel).lineRow y)) (heads.permuteRow x pop line ((Panel).lineRow y')) v
    (fun p => same _ (scope p).1) (fun p t => congrArg (heads.pointPermutation x pop line (edge (S x).pin v p,t))
      (same _ ((scope p).2 t)))
  unfold siteValue
  exact if_congr localEq rfl rfl

omit [(x : X) → Fintype (J x)] in
theorem all_siteValues (y : (Panel).row) :
    (∀ i,heads.siteValue x pop bound width site guide π limited line κ f i y ≠ 0) ↔
      ∀ v,heads.pointSiteTest x pop bound f ((Panel).physical y) (heads.permuteRow x pop line ((Panel).lineRow y)) v := by
  simp only [heads.siteValue_ne]
  constructor
  · intro h v
    simpa only [Equiv.symm_apply_apply] using h ((S x).nodes.order v)
  · exact fun h _ => h _

end Holant.Oracle.Modular.TerminalProjectors
