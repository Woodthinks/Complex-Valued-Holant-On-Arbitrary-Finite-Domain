import Holant.MachineRelayCopy

/-! Dense numbering of a recovered packet over its original working field.
A single order is shared by every query to the same point. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Oracle.Propagation
open Chart
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word}
  {V K : X → Type} [∀ x,Fintype (V x)] [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  {e : Index V} {r : Index K}
  {seed : ∀ x,V x → Prop} {step : ∀ x,V x → V x → Prop}
  {initial : ∀ x,V x × Matrix D D (K x) → Prop}
  {edge : ∀ x,V x × Matrix D D (K x) → V x × Matrix D D (K x) → Prop}
  {good : ∀ x,V x → Matrix D D (K x) → Prop}

theorem Search.numbered (s : Search enc e r initial edge)
    (l : ∀ x,Lift (seed x) (step x) (initial x) (edge x) (good x))
    {i : ∀ x,V x} (hi : e.Item false (fun _ => True) enc i)
    {n : X → ℕ} (P : ∀ x,Fin (n x) → Matrix D D (K x))
    (inj : ∀ x,Function.Injective (P x))
    (exactRange : ∀ x M,closure (seed x) (step x) (i x) ∧ good x (i x) M ↔ M ∈ Set.range (P x)) :
    ∃ order : ∀ x,Equiv.Perm (Fin (n x)),
      ∀ {Y : Type} {code : Y → Word} (t : Y → X) (j : ∀ y,Fin (n (t y))),
        Computes code (fun y => enc (t y)) → Counts code (fun y => (j y).val) →
        MatRead code (r.pull t) (fun y => P (t y) (order (t y) (j y))) := by
  let d := MatRead.array D D r
  have clock : Counts enc d.length := Index.columns_clock s.ring.clock (D × D)
  have access := d.origin (enc := enc) (ε := false) (ok := fun _ => True)
  have matrix : MatRead (d.inspect enc) (r.pull Sigma.fst) (fun z => z.2) :=
    (MatRead.item (s.ring.read _ access)).mp d.element
  let mem := fun x => Set.range (P x)
  have test : Tests (d.inspect enc) (fun z => mem z.1 z.2) :=
    (s.label l Sigma.fst _ _ access (hi.read _ access) matrix).iff fun z => exactRange z.1 z.2
  let kept := d.filter mem
  let embed (x : X) := Equiv.ofInjective (P x) (inj x)
  let ix (x : X) := (embed x).trans (kept.slot x)
  have size (x : X) : n x = kept.length x := by simpa using Fintype.card_congr (ix x)
  let ord (x : X) := (finCongr (size x)).trans (ix x).symm
  refine ⟨ord,?_⟩
  intro Y code t j ht hj
  let item (y : Y) := embed (t y) (ord (t y) (j y))
  have pos : (kept.pull t).Item false (fun _ => True) code item := by
    apply hj.cong
    intro y
    exact congrArg Fin.val ((ix (t y)).apply_symm_apply (finCongr (size (t y)) (j y))).symm
  have found := (d.filter_item mem clock test t ht item).mp pos
  exact (MatRead.item (s.ring.read _ ht)).mp found

end Holant.Oracle.Propagation
