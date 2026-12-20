import Holant.MachineRegisteredPointPermutation
import Holant.ClassicalPacketResidue

/-! A single family of physical rows reads both the line packet
measurement and its sector normalization. The only numerical comparison
is the ratio on a row whose block labels agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {σ I : Type} {L : σ → Type} [∀ t,Fintype (L t)] [Fintype I]
  {s : I → σ} (C : Family L)

theorem all_guards_for {J : Type} [Fintype J]
    (U : Tuple L s → Prop) [DecidablePred U]
    (T : J → Tuple L s → Prop) [∀ j,DecidablePred (T j)]
    (same : ∀ x,U x ↔ ∀ j,T j x)
    (test : ∀ j,C.has s (fun x => if T j x then 1 else 0)) :
    C.has s (fun x => if U x then 1 else 0) := by
  have eq : (fun x => if U x then (1 : ℂ) else 0) = (fun x => if ∀ j,T j x then 1 else 0) :=
    funext fun x => if_congr (same x) rfl rfl
  rw [eq]
  exact C.all_guards T test

end Holant.ClassicalSum.Family

namespace Holant.Oracle.Routing.Panel

def lineRow {w : ℕ} (P : Panel w) (y : P.row) : P.wire := ClassicalSum.Layout.lines y

end Holant.Oracle.Routing.Panel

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



open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet Many.Local
attribute [local instance] Pauli.Route.sumFintype

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (line : heads.PointOrder x) (code : heads.DirectCodes x)

def pointRatio (f : ∀ v,(ports (G x) v → D) → ℂ)
    (q : heads.PointBlocks x) (u : heads.PointLines x) : ℂ :=
  packetRatio (Many.ends (G x)) f
    (fun t c => heads.directLine x (c,t) (heads.pointNameEquiv x pop (c,t) (u (c,t))))
    (fun c => (terminalHead model ⟨x,c⟩).U.E (heads.selectedTag ⟨x,c⟩ (q c)))
    (List.finRange d)

variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Lines" => Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x
local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site Lines guide π limited



omit [∀ x,Fintype (J x)] in
theorem point_aligned_on_panel
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters) :
    let m := (model x).model
    ((Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
      preCatalog m.restart.valid).has (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      (fun y : (Panel).row => if heads.pointAligned x bound ((Panel).physical y) ((Panel).lineRow y)
        then 1 else 0) := by
  let m := (model x).model
  let A := (Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
    preCatalog m.restart.valid
  let rel (k : (S x).C × Fin d) (y : (Panel).row) := SameSector (l := d^2) heads.P
    heads.pointCount bound ⟨x,(Panel).physical y⟩ k ((Panel).lineRow y k)
  refine A.all_guards_for (s := Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
    (fun y => heads.pointAligned x bound ((Panel).physical y) ((Panel).lineRow y))
    rel (fun _ => Iff.rfl) ?_
  intro k
  refine (Panel).line_agreement_complex (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
    preCatalog m.restart.valid k k.1 (Sigma.fst ∘ heads.pointNameEquiv x pop k)
    (heads.permutedCatalog_reads x pop line code k) (rel k) ?_
  intro y
  exact sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,(Panel).physical y⟩ k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k)
    ((Panel).lineRow y k)

omit [∀ x,Fintype (J x)] in
theorem point_ratio_on_panel
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters)
    (f : ∀ v,(ports (G x) v → D) → ℂ)
    (available : ∀ v,Pauli.Assembly.Available ((model x).model.restart.sites.P v)
      (model x).model.restart.pool (f v))
    (value : heads.PointBlocks x → heads.PointLines x → Ω x)
    (zero : ∀ q u,¬ heads.pointAligned x bound q u → value q u = 0)
    (ratio : ∀ q u,heads.pointAligned x bound q u → ∃ a : (model x).model.place.A,
      (model x).model.place.A.subtype a = heads.pointRatio x pop f q (heads.permuteRow x pop line u) ∧
      (model x).model.place.reduce a = value q u) :
    let m := (model x).model
    ((Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
      preCatalog m.restart.valid).residue m.place.A.subtype m.place.reduce
      (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      (fun y : (Panel).row => value ((Panel).physical y) ((Panel).lineRow y)) := by
  let m := (model x).model
  let A := (Panel).sharedCatalog (heads.physicalCatalog x) (heads.permutedCatalog x pop line code) preCatalog
  let sorts := Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort
  have tied := Pauli.Sites.Selection.Plan.Viewed.tied_sites (pin := Many.ends (G x))
    m.restart.aligned (fun _ => rfl)
  refine packetRatio_residue (Many.ends (G x))
    (fun c => m.restart.sites.position (headAt (Many.ends (G x)) c))
    m.restart.sites.P f m.restart.valid tied available A sorts
    (J := fun c => Fin (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
    (fun c => (heads.physicalCatalog x).E c) (fun c => (heads.physicalCatalog x).code c)
    (fun y => (Panel).physical y) (fun c => A.watch m.restart.valid sorts (.inl c))
    (Z := fun t c => Fin (keys (l := d^2) heads.P heads.pointCount x (c,t)).length)
    (fun t c => (heads.permutedCatalog x pop line code).E (c,t))
    (fun t c => (heads.permutedCatalog x pop line code).code (c,t))
    (fun y t c => (Panel).lineRow y (c,t)) (fun t c => A.watch m.restart.valid sorts (.inr (.inl (c,t))))
    (List.finRange d) m.place
    (fun y => heads.pointAligned x bound ((Panel).physical y) ((Panel).lineRow y))
    (heads.point_aligned_on_panel x pop line code bound width site guide π limited preCatalog)
    (fun y => value ((Panel).physical y) ((Panel).lineRow y))
    (fun _ => zero _ _) (fun _ => ratio _ _)

end Holant.Oracle.Modular.TerminalProjectors
