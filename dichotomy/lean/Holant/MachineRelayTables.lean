import Holant.MachineRelayPad

/-!
# Local chart machines after propagation

The width bound specifies a common type for the graph of candidate
projectors. A single field extension suffices for every reached slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Propagation
open Chart

variable {X : Type} {enc : X → Word} {V K : X → Type} {e : Index V} {r : Index K}
  {D : Type} [∀ x, Field (K x)]
  {initial : ∀ x, V x × Matrix D D (K x) → Prop}
  {edge : ∀ x, V x × Matrix D D (K x) → V x × Matrix D D (K x) → Prop}

theorem Search.read (s : Search enc e r initial edge)
    {Y : Type} {code : Y → Word} (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    Search code (e.pull t) (r.pull t) (fun y => initial (t y)) (fun y => edge (t y)) where
  ring := s.ring.read _ ht
  count := s.count.read _ ht
  start a i M ha := s.start (t ∘ a) i M (ht.read _ ha)
  test a i j M N ha := s.test (t ∘ a) i j M N (ht.read _ ha)

variable {d n : ℕ} [∀ x, Fintype (V x)] [∀ x, Fintype (K x)] {A L Ω I : X → Type}
    [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)]
    [∀ x, Fintype (I x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
    [∀ x, Fintype (L x)] [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] {f : Index L}
    {seed : ∀ x, V x → Prop} {step : ∀ x, V x → V x → Prop}
    {init : ∀ x, V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}
    {link : ∀ x, V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) →
      V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}
    {good : ∀ x, V x → Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}

theorem Search.tables (s : Search enc e r init link)
    (l : ∀ x, Lift (seed x) (step x) (init x) (link x) (good x))
    {i : ∀ x, V x} (hi : e.Item false (fun _ => True) enc i)
    (hl : ∀ x, Fintype.card (A x) ≤ d)
    (hc : Counts enc (fun x => Fintype.card (A x)))
    (bound : Weyl.Adequate d K Ω n)
    (g : Extension.Indexed enc r f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I x → Matrix (A x × A x) (A x × A x) (K x)}
    (size : ∀ x, Fintype.card (I x) = (Fintype.card (A x)) ^ 2)
    (cut : ∀ x, Cut (Q x))
    (app : ∀ x, Weyl.Applicable (Fintype.card (A x))
      (fun j => (Q x j).map (algebraMap (K x) (Ω x))))
    (ok : ∀ x M, closure (seed x) (step x) (i x) ∧ good x (i x) M ↔
      M ∈ Set.range (pack (hl x) ∘ Q x)) :
    ∃ u : ∀ x, Weyl.Table d (A x) (L x), Weyl.Table.Window enc f u ∧
      ∀ x, Fintype.card (u x).tag.2.T ≤ Fintype.card (A x) ∧
        (u x).Fits (fun j => (Q x j).map (algebraMap (K x) (L x))) := by
  have z := s.copy l hi (P := fun x => pack (hl x) ∘ Q x)
    (fun x => (pack (hl x)).injective.comp (cut x).injective) ok
  exact Weyl.Table.varying hl hc bound g hd hp size cut (copies (Q := Q) hl z) app

end Holant.Oracle.Propagation
