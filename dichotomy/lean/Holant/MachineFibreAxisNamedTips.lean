import Holant.MachineFibreAxisTip

/-! Retained ports are the two tips of their exact cut pair. Transport their matrix by the equality of ordered tips. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)



open Oracle.Tour Oracle.Transfer Oracle.Transfer.RegisteredCycle Oracle.Chart.Transfer
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition Channel.Filtration.Link

variable {k : Type} [Field k] (ν : Descent.Place k) {n : ℕ}
  (frame : ∀ e,AxisFrame D (B.axisCarrier x e) k)
  (project : End n → Matrix (D × D) (D × D) k)
  (entry : End n → End n → MapOn (D × D) k)

local notation "wire" => (fun z : AxisEnds (W:=W) (Ω:=Ω) => (B.axisPin edge z).1)
local notation "spin" => (B.axisSpin x)
local notation "port" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)))
local notation "source₀" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  padPair (B.rowSpin edge x h q.1 (retainedPairPort x T q b).val)
    (B.rowSpin edge x h q.1 (retainedPairPort x T q (!b)).val)
    (directedRetainedPair x T q b))


omit [DecidableEq D] in
set_option maxHeartbeats 12000 in
theorem coverBlock_read_source (u : Ω × V) (R : CoverBlock (A:=A) (F:=F) x u)
    (p : R.ready.Pairs)
    (N : ∀ b : Bool, Matrix (W.Row u.2 (x u.1 u.2).val (R.ready.tip p b))
      (W.Row u.2 (x u.1 u.2).val (R.ready.tip p (!b))) ℂ)
    (fwd : N false = Change.Ready.Retained.moved R.Q
      (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val) p)
    (rev : N true = (N false)ᵀ) (c : Bool) {Y Z : Type}
    (l : Y ≃ W.Row u.2 (x u.1 u.2).val (R.ready.tip p c))
    (r : Y ≃ W.Row u.2 (x u.1 u.2).val (R.ready.tip p (!c))) (M : Matrix Y Y k)
    (i : W.Row u.2 (x u.1 u.2).val (R.ready.tip p c) ↪ Z)
    (j : W.Row u.2 (x u.1 u.2).val (R.ready.tip p (!c)) ↪ Z)
    (reads : PairReading (F:=F) x ν u (R.ready.tip p c) (R.ready.tip p (!c)) l r M)
    (hs : R.ready.tip p c ∈ retained x u) (ht : R.ready.tip p (!c) ∈ retained x u) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (padPair i j (N c))
      (padPair (l.toEmbedding.trans i) (r.toEmbedding.trans j) M) :=
  OrientedPair.read (R := W.Positions u.2) (D := D) (Y := W.Row u.2 (x u.1 u.2).val)
    (z := W.ketAt f u.2 (x u.1 u.2).val) (L := rowFrame F u.2 (x u.1 u.2).val)
    (u := Mark A u.2 (x u.1 u.2).val) (E := Y) (Z := Z) ν R p N ⟨fwd,rev⟩ c l r M i j (reads hs ht)


omit [DecidableEq D] in
set_option maxHeartbeats 16000 in
theorem coverBlock_read_named (u : Ω × V) (R : CoverBlock (A:=A) (F:=F) x u)
    (p : R.ready.Pairs) (a : Bool → W.Positions u.2) (ea : a = R.ready.tip p)
    (P : Matrix (W.Row u.2 (x u.1 u.2).val (a false)) (W.Row u.2 (x u.1 u.2).val (a true)) ℂ)
    (ep : HEq P (Change.Ready.Retained.moved R.Q
      (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val) p))
    (N : ∀ b : Bool, Matrix (W.Row u.2 (x u.1 u.2).val (a b))
      (W.Row u.2 (x u.1 u.2).val (a (!b))) ℂ)
    (fwd : N false = P) (rev : N true = Pᵀ)
    (c : Bool) {Y Z : Type}
    (l : Y ≃ W.Row u.2 (x u.1 u.2).val (a c))
    (r : Y ≃ W.Row u.2 (x u.1 u.2).val (a (!c))) (M : Matrix Y Y k)
    (i : W.Row u.2 (x u.1 u.2).val (a c) ↪ Z)
    (j : W.Row u.2 (x u.1 u.2).val (a (!c)) ↪ Z)
    (reads : PairReading (F:=F) x ν u (a c) (a (!c)) l r M)
    (hs : a c ∈ retained x u) (ht : a (!c) ∈ retained x u) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (padPair i j (N c))
      (padPair (l.toEmbedding.trans i) (r.toEmbedding.trans j) M) := by
  subst a
  have first := fwd.trans (eq_of_heq ep)
  have last := rev.trans (congrArg Matrix.transpose fwd.symm)
  exact coverBlock_read_source (A:=A) (F:=F) (W:=W) (Ω:=Ω) (f:=f) (Y:=Y) (Z:=Z)
    x ν u R p N first last c l r M i j reads hs ht

end Holant.Pauli.Sites.Selection.Plan.Viewed
