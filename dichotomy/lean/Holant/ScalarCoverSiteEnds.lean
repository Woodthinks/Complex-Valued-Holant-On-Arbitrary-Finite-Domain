import Holant.ScalarCoverTerminalAxis

/-! The positions at a vertex are exactly its active formal ends.
Both directions use the original wire incidence, including the two
distinct incidences of a self-loop. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (v : Fin (G x).vertices)

def siteEnd (i : (W).Positions v) : Data.FormalEnd (S x) d :=
  routeFormalEnd (model:=model) x ⟨⟨v,i.1⟩,i.2⟩

theorem siteEnd_incidence (i : (W).Positions v) :
    (S x).formalIncidence (siteEnd (model:=model) x v i) = ⟨v,i.1⟩ :=
  routeFormalEnd_incidence (model:=model) x ⟨⟨v,i.1⟩,i.2⟩

theorem siteEnd_owner (i : (W).Positions v) :
    (S x).formalOwner (siteEnd (model:=model) x v i) = v :=
  congrArg Sigma.fst (siteEnd_incidence (model:=model) x v i)

theorem siteEnd_injective : Function.Injective (siteEnd (model:=model) x v) := by
  intro i j eq
  have ports : (⟨v,i.1⟩ : Σ u,ports (G x) u) = ⟨v,j.1⟩ :=
    (siteEnd_incidence (model:=model) x v i).symm.trans
      ((congrArg (S x).formalIncidence eq).trans (siteEnd_incidence (model:=model) x v j))
  have names := routeFormalEnd_injective (model:=model) x eq
  exact Sigma.ext (eq_of_heq (Sigma.mk.inj ports).2) (Sigma.mk.inj names).2

theorem siteEnd_of_degree (large : ∀ x,d < p x) (t : Data.FormalEnd (S x) d)
    (positive : 0 < Data.formalJointDegree joint choice live x t.1)
    (owner : (S x).formalOwner t = v) : ∃ i,siteEnd (model:=model) x v i = t := by
  obtain ⟨w,hw⟩ := (heads.terminalAxisNumber_range joint choice live x large t.1).mpr positive
  let edge := fun _ : Fin (G x).edges => Equiv.refl Unit
  obtain ⟨u,hu⟩ := ((B).axisPin edge).surjective (w,t.2)
  have side : ((B).axisPin edge u).2 = t.2 := congrArg Prod.snd hu
  have target : siteEnd (model:=model) x u.1.2 u.2 = t :=
    (terminalAxisNumber_end (model:=model) x edge u).symm.trans (Prod.ext
      ((congrArg (terminalAxisNumber (model:=model) x) (congrArg Prod.fst hu)).trans hw)
      side)
  have same : u.1.2 = v := (siteEnd_owner (model:=model) x u.1.2 u.2).symm.trans
    ((congrArg (S x).formalOwner target).trans owner)
  rw [← same]
  exact ⟨u.2,target⟩

theorem siteEnd_choice (a : (W).LabelsAt v) (row : a = heads.choiceLocalRow x (choice x) (live x) v)
    (i : (W).Positions v) :
    heads.encodePoint x ((W).point v a i) =
      heads.choicePoint x (choice x) (siteEnd (model:=model) x v i) := by
  apply Prod.ext
  · rfl
  · change heads.routeBlockNames x ⟨⟨v,i.1⟩,i.2⟩ (a i.1) =
      choice x ((S x).formalWire (routeFormalEnd (model:=model) x ⟨⟨v,i.1⟩,i.2⟩))
    rw [routeFormalEnd_wire,← heads.localLabels_number x v a i.1 i.2,row]
    exact heads.choiceLocalRow_number x (choice x) (live x) v i.1

variable {f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ}
  (a : (model x).model.scan.Selection.LabelsAt v)
  (row : a = heads.choiceLocalRow x (choice x) (live x) v)

include row in
theorem siteEnd_choiceHit (i : (W).Positions v) :
    heads.choiceHit x (choice x) f (siteEnd (model:=model) x v i) ↔ i ∈ (W).retainedAt f v a := by
  have point := heads.siteEnd_choice choice live x v a row i
  rw [(W).retained_iff f v a i]
  constructor
  · rintro ⟨u,hu,hit⟩
    have same := heads.encodePoint_injective x (hu.trans point.symm)
    subst u
    exact hit
  · exact fun hit => ⟨_,point,hit⟩

include row in
theorem siteEnd_bond {c : ℂ} (ready : Change.Ready (c • (W).ketAt f v a))
    {i j : (W).Positions v} (linked : ready.Bond i j) :
    heads.choiceEdge x (choice x) f (siteEnd (model:=model) x v i) (siteEnd (model:=model) x v j) :=
  ⟨_,_,heads.siteEnd_choice choice live x v a row i,heads.siteEnd_choice choice live x v a row j,
    v,a,c,ready,i,j,linked,rfl,rfl⟩

end Holant.Oracle.Modular.TerminalProjectors
