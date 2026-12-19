import Holant.MachineCutPad
import Holant.MachineExchangeLabels

/-!
# Uniform sector recovery at variable cardinality

The number and dimensions of the blocks may vary with the input.
A factorial degree for the chosen upper bound handles all the local
cuts. The output includes a direct equality to each original projector
under the chosen extension embedding, up to ordering of the live labels.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
namespace Cut
variable {X H I : Type} [Fintype I] [Fintype H]
  {K : X → Type} [∀ x, Field (K x)] {enc : X → Word} {e : Index K}

theorem Padded.test (g : e.RingOps false (fun _ => True) enc)
    {P : ∀ x, I → Matrix H H (K x)} (h : ∀ i, MatRead enc e (fun x => P x i)) :
    Tests enc (fun x => Padded (P x)) := by
  have i : Tests enc (fun x => ∀ t, P x t * P x t = P x t) :=
    Known.all fun t => (MatRead.mul g (h t) (h t)).eq (h t)
  have j : Tests enc (fun x => ∀ s t, s ≠ t → P x s * P x t = 0) :=
    Known.all fun s => Known.all fun t => (Known.const _ (s ≠ t)).imp
      ((MatRead.mul g (h s) (h t)).eq (MatRead.zero g H H))
  exact (i.and j).iff (fun _ => ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun r => ⟨r.idem,r.orth⟩⟩)

def slices {k : Type} (R : Matrix (I × H) H k) (i : I) := Matrix.of fun a b => R (i,a) b

theorem Padded.search (g : e.RingOps false (fun _ => True) enc)
    {M : ∀ x, Matrix (H × H) (H × H) (K x)} (hm : MatRead enc e M)
    (ok : ∀ x, ∃ P : I → Matrix H H (K x), Padded P ∧ M x = copy P) :
    ∃ P : ∀ x, I → Matrix H H (K x), (∀ i, MatRead enc e (fun x => P x i)) ∧
      ∀ x, Padded (P x) ∧ M x = copy (P x) := by
  let p := fun x (R : Matrix (I × H) H (K x)) =>
    Padded (slices R) ∧ M x = copy (slices R)
  have h : ∀ x, ∃ R, p x R := by
    intro x
    obtain ⟨P,hp⟩ := ok x
    exact ⟨Matrix.of fun i j => P i.1 i.2 j,hp⟩
  have t : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (R : ∀ y, Matrix (I × H) H (K (r y))),
      Computes code (fun y => enc (r y)) → MatRead code (e.pull r) R →
      Tests code (fun y => p (r y) (R y)) := by
    intro Y code r R hr hR
    have u : ∀ i, MatRead code (e.pull r) (fun y => slices (R y) i) :=
      fun i a b => hR (i,a) b
    exact (Padded.test (g.read r hr) (P := fun y => slices (R y)) u).and
      ((hm.read r hr).eq (tensor (g.read r hr) (P := fun y => slices (R y)) u))
  obtain ⟨R,hR,v⟩ := MatRead.choose g p t h
  exact ⟨fun x => slices (R x),fun i a b => hR (i,a) b,v⟩

variable [DecidableEq H]
  {L Ω : X → Type} [∀ x, Fintype (K x)] [∀ x, Field (L x)]
  [∀ x, Fintype (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (Ω x)] {f : Index L} {m : ℕ}

theorem many (g : Extension.Indexed enc e f) (θ : ∀ x, L x →ₐ[K x] Ω x)
    {J : X → Type} [∀ x, Fintype (J x)]
    (hI : ∀ x, Fintype.card (J x) ≤ m) (d : ∀ x, m.factorial ∣ Module.finrank (K x) (L x))
    {M : ∀ x, Matrix (H × H) (H × H) (K x)} (hm : MatRead enc e M)
    {Q : ∀ x, J x → Matrix H H (Ω x)} (hQ : ∀ x, Cut (Q x))
    (he : ∀ x, (algebraMap (K x) (Ω x)).mapMatrix (M x) = copy (Q x)) :
    ∃ P : ∀ x, Fin m → Matrix H H (L x), (∀ i, MatRead enc f (fun x => P x i)) ∧
      ∀ x, Padded (P x) ∧ ∃ r : Used (P x) ≃ J x,
        ∀ i, (θ x).toRingHom.mapMatrix (P x i.val) = Q x (r i) := by
  classical
  let N := fun x => (algebraMap (K x) (L x)).mapMatrix (M x)
  have hN : MatRead enc f N := fun i j => g.embed id _ (.identity _) (hm i j)
  have h (x) : ∃ P : Fin m → Matrix H H (L x), Padded P ∧ N x = copy P := by
    obtain ⟨P,hp,t,_⟩ := descend (θ x) (hI x) (d x) (hQ x) (he x)
    obtain ⟨R,hR,u⟩ := pad hp (J := Fin m) (by simpa using hI x)
    exact ⟨R,hR,t.trans u⟩
  obtain ⟨P,hp,k⟩ := Padded.search g.field hN h
  refine ⟨P,hp,fun x => ⟨(k x).1,?_⟩⟩
  apply Padded.matching (θ x).toRingHom (k x).1 (hQ x)
  rw [← (k x).2,← he x]
  exact Matrix.ext fun i j => (θ x).commutes _

end Cut
end Holant.Oracle.Chart
