import Holant.ScalarCoverProbeApply

/-! A single call on the book of all vertex incidences provides
a consistent matrix family for subsequent repeated lookups. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Oracle Oracle.Book Oracle.Chart
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {J : X → Type} [∀ x,Field (J x)] {e : Oracle.Index J} {v : ∀ x,(S x).W}

omit [Nonempty D] [∀ x,Field (J x)] in
theorem probePorts_exists (h : InputData enc S) (node : Read enc (fun x => (S x).nodes) v)
    (P : ∀ x,(S x).I (v x) → Matrix D D (J x) → Prop)
    (source : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,(S (r y)).I (v (r y))),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).pos (v (r y))) i →
      ∃ B : ∀ y,Matrix D D (J (r y)),MatRead code (e.pull r) B ∧ ∀ y,P (r y) (i y) (B y)) :
    ∃ R : ∀ x,(S x).I (v x) → Matrix D D (J x),
      ProbePorts enc e S v R ∧ ∀ x i,P x i (R x i) := by
  let A := fun x => (S x).I (v x)
  let B := fun x => (S x).pos (v x)
  let t : Oracle.Index A := ⟨fun x => (B x).entries.length,fun x => (B x).order⟩
  have origin : Computes (t.inspect enc) (fun y => enc y.1) := t.origin
  have pos : Listable enc B := h.pos id v (.identity _) node
  have here : Read (t.inspect enc) (fun y => B y.1) (fun y => y.2) := by
    refine (Book.at_slot (pos.read Sigma.fst origin) (fun y => t.slot y.1 y.2) t.element).cong ?_
    exact fun y => (B y.1).order.symm_apply_apply _
  obtain ⟨M,read,lift⟩ := source Sigma.fst (fun y => y.2) origin here
  refine ⟨fun x i => M ⟨x,i⟩,?_,fun x i => lift ⟨x,i⟩⟩
  intro Y code r i hr hi
  let s := fun y => (⟨r y,i y⟩ : Σ x,A x)
  have hs : Computes code (fun y => t.inspect enc (s y)) :=
    t.call (a:=r) (v:=i) hr (Book.listed (pos.read r hr) hi)
  exact read.read s hs

end Holant.Channel.Filtration.Data
