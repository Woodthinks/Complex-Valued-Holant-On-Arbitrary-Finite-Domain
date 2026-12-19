import Holant.MachineRegisterBuild
import Holant.MachineObserve

/-!
# Exact finite-field evaluation of an uncoordinatized register

The required degree is fixed before the input is chosen. The search,
quadratic evaluation and return to the ground field are performed by
the same polynomial-time machine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Oracle Oracle.Chart Oracle.Chart.Weyl Oracle.Propagation

variable {X : Type} {enc : X → Word} {K Ω : X → Type}
  [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (Ω x)] [∀ x, IsAlgClosed (Ω x)]
  {d w : ℕ} {e : Index K} {R : ∀ x, Source (K x)}
  {p : X → ℕ} [∀ x, Fact (p x).Prime] [∀ x, CharP (K x) (p x)]

theorem Access.compute (z : Access enc e R)
    (h : ∀ x, (R x).Valid d w (Ω x))
    (obs : Observed enc e R) (g : e.RingOps false (fun _ => True) enc)
    (hp : ∀ x, d < p x) :
    e.Item false (fun _ => True) enc (fun x => (R x).value) := by
  obtain ⟨n,hn,bound⟩ := adequate d K Ω
  apply Extension.enlarge p g n hn
  intro L _ _ _ _ _ f hf hd
  obtain ⟨A,hA⟩ := z.build h obs bound hf (fun x => (hd x).symm.dvd) hp
    (fun x => IsAlgClosed.lift)
  exact hA.answer hf.field hp

variable {V : X → Type} [∀ x, Fintype (V x)] {a : Index V}
  {seed : ∀ x, V x → Prop} {step : ∀ x, V x → V x → Prop}
  {init : ∀ x, V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}
  {link : ∀ x, V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) →
    V x × Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}
  {good : ∀ x, V x → Matrix (Fin d × Fin d) (Fin d × Fin d) (K x) → Prop}

omit [∀ x, IsAlgClosed (Ω x)] in
theorem from_search (h : ∀ x, (R x).Valid d w (Ω x))
    (s : Search enc a e init link)
    (l : ∀ x, Lift (seed x) (step x) (init x) (link x) (good x))
    {i : ∀ x, Fin (R x).n → V x}
    (hi : (a.pull Sigma.fst).Item false (fun _ => True) ((wireIndex R).inspect enc)
      (fun t : Wire R => i t.1 t.2))
    (ok : ∀ x j M, closure (seed x) (step x) (i x j) ∧ good x (i x j) M ↔
      M ∈ Set.range (Propagation.pack ((h x).width j) ∘ (R x).Q j)) :
    Observed enc e R := by
  have ht := (wireIndex R).origin (enc := enc) (ε := false) (ok := fun _ => True)
  let _ : ∀ t : Wire R, Fintype ((R t.1).I t.2) := fun t => (R t.1).tags _
  apply observed h
  exact (s.read Sigma.fst ht).copy (fun t => l t.1) hi
    (P := fun t => Propagation.pack ((h t.1).width t.2) ∘ (R t.1).Q t.2)
    (fun t => (Propagation.pack ((h t.1).width t.2)).injective.comp
      ((h t.1).cut t.2).injective) (fun t => ok t.1 t.2)

end Holant.Quadratic.Mixed.WeylNetwork.Source
