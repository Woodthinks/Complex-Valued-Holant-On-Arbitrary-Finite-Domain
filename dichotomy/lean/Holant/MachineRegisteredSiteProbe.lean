import Holant.MachineRegisteredSiteTest
import Holant.ClassicalPacketLocalTest

/-! At each vertex, the physical catalogue tests agreement of every
incident packet with the selected sector and nonvanishing of the
local matrix coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {σ I K : Type} {L : σ → Type} [∀ t,Fintype (L t)] [Fintype I]
  [Field K] {s : I → σ} (C : Family L)

theorem guard_support (ν : Descent.Place K)
    (T : Tuple L s → Prop) [DecidablePred T] (P : Tuple L s → Prop)
    (f : Tuple L s → ℂ)
    (test : C.has s (fun x => if T x then 1 else 0)) (trace : C.has s f)
    (eq : ∀ x,P x ↔ T x ∧ f x ≠ 0) :
    (C.integral ν.A.subtype).Realizes ν.reduce s {x | P x} := by
  let g (x : Tuple L s) := (if T x then (1 : ℂ) else 0) * f x
  have seen : C.has s g := C.mul test trace
  refine ⟨fun x => if g x ≠ 0 then 1 else 0,?_,fun x => ?_⟩
  · change C.has s (fun x => ν.A.subtype (if g x ≠ 0 then 1 else 0))
    simpa only [apply_ite ν.A.subtype,map_one,map_zero] using C.indicator seen
  by_cases h : T x <;> simp [eq,g,h]

end Holant.ClassicalSum.Family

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
  (line : heads.PointOrder x) (code : heads.DirectCodes x)
variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Lines" => Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x
local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site Lines guide π limited


omit [(x : X) → Fintype (J x)] in
theorem site_aligned_on_panel
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters)
    (v : (S x).W) :
    let m := (model x).model
    ((Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
      preCatalog m.restart.valid).has (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      (fun y : (Panel).row => if heads.siteAligned x bound ((Panel).physical y) ((Panel).lineRow y) v
        then 1 else 0) := by
  let m := (model x).model
  let A := (Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
    preCatalog m.restart.valid
  let rel (i : (S x).I v) (t : Fin d) (y : (Panel).row) :=
    let k := (edge (S x).pin v i,t)
    SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,(Panel).physical y⟩ k ((Panel).lineRow y k)
  refine A.all_guards_for (s := Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
    (fun y => heads.siteAligned x bound ((Panel).physical y) ((Panel).lineRow y) v)
    (fun i y => ∀ t,rel i t y) (fun _ => Iff.rfl) ?_
  intro i
  refine A.all_guards_for (fun y => ∀ t,rel i t y) (rel i) (fun _ => Iff.rfl) ?_
  intro t
  let k := (edge (S x).pin v i,t)
  refine (Panel).line_agreement_complex (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
    preCatalog m.restart.valid k k.1 (Sigma.fst ∘ heads.pointNameEquiv x pop k)
    (heads.permutedCatalog_reads x pop line code k) (rel i t) ?_
  intro y
  exact sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,(Panel).physical y⟩ k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k)
    ((Panel).lineRow y k)

omit [(x : X) → Fintype (J x)] in
theorem site_test_on_panel
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters)
    (f : ∀ v,(ports (G x) v → D) → ℂ)
    (available : ∀ v,Pauli.Assembly.Available ((model x).model.restart.sites.P v)
      (model x).model.restart.pool (f v))
    (v : (S x).W) :
    let m := (model x).model
    (((Panel).sharedFamily (heads.physicalCatalog x) (heads.permutedCatalog x pop line code)
      preCatalog m.restart.valid).integral m.place.A.subtype).Realizes m.place.reduce
      (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      {y : (Panel).row | heads.pointSiteTest x pop bound f ((Panel).physical y)
        (heads.permuteRow x pop line ((Panel).lineRow y)) v} := by
  let m := (model x).model
  let A := (Panel).sharedCatalog (heads.physicalCatalog x) (heads.permutedCatalog x pop line code) preCatalog
  let sorts := Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort
  have tied := Pauli.Sites.Selection.Plan.Viewed.tied_sites (pin := Many.ends (G x))
    m.restart.aligned (fun _ => rfl)
  let name (y : (Panel).row) (t : Fin d) (c : (S x).C) :=
    heads.pointNameEquiv x pop (c,t) (heads.permuteRow x pop line ((Panel).lineRow y) (c,t))
  let B (y : (Panel).row) (t : Fin d) (c : (S x).C) := heads.directLine x (c,t) (name y t c)
  let value (y : (Panel).row) := packetLocalTrace (Many.ends (G x)) f (B y) (List.finRange d) v
  have shown : (A.family m.restart.valid).has sorts value :=
    packetLocalTrace_has (Many.ends (G x)) f
      (fun c => m.restart.sites.position (headAt (Many.ends (G x)) c))
      m.restart.sites.P m.restart.valid tied available A sorts
      (Z := fun t c => Fin (keys (l := d^2) heads.P heads.pointCount x (c,t)).length)
      (fun t c => (heads.permutedCatalog x pop line code).E (c,t))
      (fun t c => (heads.permutedCatalog x pop line code).code (c,t))
      (fun y t c => (Panel).lineRow y (c,t)) (fun t c => A.watch m.restart.valid sorts (.inr (.inl (c,t))))
      (List.finRange d) v
  refine Family.guard_support _ m.place
    (fun y : (Panel).row => heads.siteAligned x bound ((Panel).physical y) ((Panel).lineRow y) v)
    _ value (heads.site_aligned_on_panel x pop line code bound width site guide π limited preCatalog v)
    ((A.family m.restart.valid).has_in_withPins shown) ?_
  intro y
  refine and_congr (heads.siteAligned_permute x pop line bound _ _ v) ?_
  symm
  exact packetLocalTrace_ne (Many.ends (G x)) f (B y) (List.finRange d) v
    (fun t c => heads.pointAction x (c,t) (name y t c))
    (fun t c => (trace ((terminalHead model ⟨x,c⟩).U.E
      (heads.selectedTag ⟨x,c⟩ (name y t c).1)))⁻¹)
    (fun t c => heads.directLine_outer x (c,t) (name y t c))
    (fun t c => inv_ne_zero ((terminalHead model ⟨x,c⟩).U.panel.sectors.strict _).ne')

end Holant.Oracle.Modular.TerminalProjectors
