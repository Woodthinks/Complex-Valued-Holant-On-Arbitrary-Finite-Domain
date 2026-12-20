import Holant.MachineRegisteredPointPermutation

/-! Read the label for a single axis in its local sector. A default
value makes this function total on arbitrary rows. Its applications
to numerical line indices all have a matching sector. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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


open Data.TerminalLineAlphabet
variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x) (k : (terminalData T G ρ e i₀ z x).C × Fin (Fintype.card D))
  (j : Fin (Fintype.card D))

def axisLabel : Fin (heads.pointCount x k.1 k.2 j) :=
  let o := heads.pointNameEquiv x pop k (u k)
  if h : Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ o.1 = j then
    Fin.cast (congrArg (heads.pointCount x k.1 k.2) h) o.2
  else ⟨0,heads.pointCount_positive x k.1 k.2 j⟩

theorem axisLabel_eq
    (matchLabel : Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩
      (heads.pointNameEquiv x pop k (u k)).1 = j) :
    heads.axisLabel x pop u k j =
      Fin.cast (congrArg (heads.pointCount x k.1 k.2) matchLabel)
        (heads.pointNameEquiv x pop k (u k)).2 := by
  unfold axisLabel
  exact dite_eq_left matchLabel

theorem axisLabel_permute (line : heads.PointOrder x)
    (matchLabel : Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩
      (heads.pointNameEquiv x pop k (u k)).1 = j) :
    heads.axisLabel x pop (heads.permuteRow x pop line u) k j =
      line k.1 k.2 j (heads.axisLabel x pop u k j) := by
  subst j
  have read := heads.pointPermutation_eq x pop line k (u k)
  have matchP := congrArg (fun o : LineName heads.P heads.pointCount x k =>
    Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ o.1) read
  rw [heads.axisLabel_eq x pop u k _ rfl,
    heads.axisLabel_eq x pop (heads.permuteRow x pop line u) k _ matchP]
  exact Fin.ext (congrArg (fun o : LineName heads.P heads.pointCount x k => o.2.val) read)

variable {w : ℕ} (bound : Fintype.card D ≤ w) (q : heads.PointBlocks x)

theorem axisLabel_sector
    (h : SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k)) :
    (heads.pointNameEquiv x pop k (u k)).1 = q k.1 :=
  (sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k) (u k)).mp h

theorem axisLabel_decoded
    (r : Fin (heads.pointCount x k.1 k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ (q k.1))))
    (read : u k = selectedPacketCode (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
      (heads.pointCount_bound x k.1 k.2 _) r) :
    heads.axisLabel x pop u k (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ (q k.1)) = r := by
  have eq : heads.pointNameEquiv x pop k (u k) = ⟨q k.1,r⟩ := by
    rw [read]
    exact lineUnion_packet (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
      (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k) r
  have label := congrArg (fun o : LineName heads.P heads.pointCount x k =>
    Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ o.1) eq
  rw [heads.axisLabel_eq x pop u k _ label]
  exact Fin.ext (congrArg (fun o : LineName heads.P heads.pointCount x k => o.2.val) eq)

end Holant.Oracle.Modular.TerminalProjectors
