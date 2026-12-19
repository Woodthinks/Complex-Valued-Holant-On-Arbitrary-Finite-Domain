import Holant.MachineCutFrobenius
import Holant.MachineMatRead

/-!
# Finding projection labels on the machine

A single finite search returns a complete set of sector projectors.
The proof matches these labels bijectively to the original labels,
without a requested order, cyclicity or rank restriction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Cut
open scoped Kronecker
variable {X I H : Type} [Fintype I] [Fintype H] [DecidableEq H]
  {K : X → Type} [∀ x, Field (K x)] {enc : X → Word} {e : Index K}

section Test

variable (g : e.RingOps false (fun _ => True) enc)
variable {P : ∀ x, I → Matrix H H (K x)} (h : ∀ i, MatRead enc e (fun x => P x i))
include g h

omit [DecidableEq H] in
theorem test : Tests enc (fun x => Cut (P x)) := by
  have i : Tests enc (fun x => ∀ t, P x t * P x t = P x t) :=
    Known.all fun t => (MatRead.mul g (h t) (h t)).eq (h t)
  have j : Tests enc (fun x => ∀ s t, s ≠ t → P x s * P x t = 0) :=
    Known.all fun s => Known.all fun t => (Known.const _ (s ≠ t)).imp
      ((MatRead.mul g (h s) (h t)).eq (MatRead.zero g H H))
  have v : Tests enc (fun x => ∀ t, P x t ≠ 0) :=
    Known.all fun t => ((h t).eq (MatRead.zero g H H)).not
  exact (i.and (j.and v)).iff (fun _ =>
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun r => ⟨r.idem,r.orth,r.live⟩⟩)

omit [Fintype H] [DecidableEq H] in
theorem tensor : MatRead enc e (fun x => copy (P x)) :=
  MatRead.sum g (M := fun x i => P x i ⊗ₖ P x i) (fun i => MatRead.pair g (h i) (h i))

end Test

omit [DecidableEq H] in
theorem search (g : e.RingOps false (fun _ => True) enc)
    {M : ∀ x, Matrix (H × H) (H × H) (K x)} (hm : MatRead enc e M)
    (feasible : ∀ x, ∃ P : I → Matrix H H (K x), Cut P ∧ M x = copy P) :
    ∃ P : ∀ x, I → Matrix H H (K x), (∀ i, MatRead enc e (fun x => P x i)) ∧
      ∀ x, Cut (P x) ∧ M x = copy (P x) := by
  let T := I × H × H
  let b := e.columns T
  let W : ∀ x, (T → K x) → I → Matrix H H (K x) :=
    fun _ u i => Matrix.of fun s t => u (i,s,t)
  let q := fun x (u : T → K x) => Cut (W x u) ∧ M x = copy (W x u)
  have r := b.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have a : ∀ i : I, MatRead (b.inspect enc) (e.pull Sigma.fst)
      (fun y => W y.1 y.2 i) :=
    fun i s t => (Index.columns_item (e := e.pull Sigma.fst) (B := T)
      (g.clock.read Sigma.fst r) (fun y => y.2)).mp b.element (i,s,t)
  have j := g.read Sigma.fst r
  have z : Tests (b.inspect enc) (fun y => q y.1 y.2) :=
    (test j (P := fun y => W y.1 y.2) a).and ((hm.read _ r).eq (tensor j
      (P := fun y => W y.1 y.2) a))
  have ok (x) : ∃ u, q x u := by
    obtain ⟨P,hP⟩ := feasible x
    exact ⟨fun s => P s.1 s.2.1 s.2.2,hP⟩
  obtain ⟨v,hv,w⟩ := b.witness q (Index.columns_clock g.clock T) z ok
  exact ⟨fun x => W x (v x),fun i s t => (Index.columns_item g.clock v).mp hv (i,s,t),w⟩

variable {L Ω : X → Type} [∀ x, Fintype (K x)] [∀ x, Field (L x)]
  [∀ x, Fintype (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (Ω x)] {f : Index L} {m : ℕ}

theorem extract (g : Extension.Indexed enc e f) (θ : ∀ x, L x →ₐ[K x] Ω x)
    (hI : Fintype.card I ≤ m) (d : ∀ x, m.factorial ∣ Module.finrank (K x) (L x))
    {M : ∀ x, Matrix (H × H) (H × H) (K x)} (hm : MatRead enc e M)
    {Q : ∀ x, I → Matrix H H (Ω x)} (hQ : ∀ x, Cut (Q x))
    (he : ∀ x, (algebraMap (K x) (Ω x)).mapMatrix (M x) = copy (Q x)) :
    ∃ P : ∀ x, I → Matrix H H (L x), (∀ i, MatRead enc f (fun x => P x i)) ∧
      ∀ x, Cut (P x) ∧ ∃ r : Equiv.Perm I,
        ∀ i, (θ x).toRingHom.mapMatrix (P x i) = Q x (r i) := by
  let N := fun x => (algebraMap (K x) (L x)).mapMatrix (M x)
  have hN : MatRead enc f N := fun i j => g.embed id _ (.identity _) (hm i j)
  have h (x) : ∃ P : I → Matrix H H (L x), Cut P ∧ N x = copy P := by
    obtain ⟨P,hp,t,_⟩ := descend (θ x) hI (d x) (hQ x) (he x)
    exact ⟨P,hp,t⟩
  obtain ⟨P,hp,k⟩ := search g.field hN h
  refine ⟨P,hp,fun x => ⟨(k x).1,?_⟩⟩
  apply unique (mapped _ (k x).1) (hQ x)
  rw [← copy_map,← (k x).2,← he x]
  exact Matrix.ext fun i j => (θ x).commutes _

end Holant.Oracle.Chart.Cut
