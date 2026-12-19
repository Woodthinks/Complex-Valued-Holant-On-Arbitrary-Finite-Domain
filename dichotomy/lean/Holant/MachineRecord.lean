import Holant.MachineWidth
import Holant.MachineRingFold

/-! Lists of values in an indexed finite field. Each element is stored
by its unary position; all intermediate sums have the same bound. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions

namespace Index
variable {X : Type} {A : X → Type} (e : Index A)
def scalar (x : X) (v : A x) : Word := unary (e.slot x v).val

theorem scalar_size (x : X) (v : A x) : (e.scalar x v).length ≤ e.length x := by
  rw [scalar,unary,List.length_replicate]
  exact (e.slot x v).isLt.le

theorem scalar_unique (x : X) : Function.Injective (e.scalar x) := by
  intro v w h
  have t := congrArg List.length h
  simp only [scalar,unary,List.length_replicate] at t
  exact (e.slot x).injective (Fin.ext t)

end Index

variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K} {v w : ∀ x, K x}

theorem Tape.item (hv : Tape enc e.scalar v) : e.Item false (fun _ => True) enc v := hv

theorem Index.Item.tape (hv : e.Item false (fun _ => True) enc v) : Tape enc e.scalar v := hv

namespace Index.RingOps
variable [∀ x, CommRing (K x)] (a : e.RingOps false (fun _ => True) enc)
variable {A : X → Type} {b : ∀ x, A x → Word} {l : ∀ x, List (A x)} {f : ∀ x, A x → K x}
include a

theorem listSum (hl : Tape enc (fun x => Tape.array (b x)) l)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => b (r y)) v →
      (e.pull r).Item false (fun _ => True) code (fun y => f (r y) (v y))) :
    e.Item false (fun _ => True) enc (fun x => ((l x).map (f x)).sum) := by
  apply Tape.item
  refine hl.prefixes (fun x t => (t.map (f x)).sum) a.zero.tape ?_ a.clock.size ?_
  · intro Y code r v s hr hv _ hs
    have z : (e.pull r).Item false (fun _ => True) code (fun y => ((s y).map (f (r y))).sum) := hs
    exact ((a.read r hr).add z (hf r _ hr hv)).tape.cong (fun y => by simp)
  · exact fun x _ _ => e.scalar_size _ _

theorem listProd (hl : Tape enc (fun x => Tape.array (b x)) l)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => b (r y)) v →
      (e.pull r).Item false (fun _ => True) code (fun y => f (r y) (v y))) :
    e.Item false (fun _ => True) enc (fun x => ((l x).map (f x)).prod) := by
  apply Tape.item
  refine hl.prefixes (fun x t => (t.map (f x)).prod) a.one.tape ?_ a.clock.size ?_
  · intro Y code r v s hr hv _ hs
    have z : (e.pull r).Item false (fun _ => True) code (fun y => ((s y).map (f (r y))).prod) := hs
    exact ((a.read r hr).mul z (hf r _ hr hv)).tape.cong (fun y => by simp)
  · exact fun x _ _ => e.scalar_size _ _

variable {S : X → Schema} {i : ∀ x, (S x).I} {d : ℕ}
theorem sumLetters (g : Catalogued enc S d) (hi : Tape enc (fun x => (S x).name) i)
    {u : ∀ x, (S x).D (i x) → K x}
    (hu : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).D (i (r y))),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).letter (i (r y))) v →
      (e.pull r).Item false (fun _ => True) code (fun y => u (r y) (v y))) :
    e.Item false (fun _ => True) enc (fun x => ∑ j, u x j) := by
  apply (a.listSum (f := u) ((g.letters hi).dedup (fun _ => Schema.distinct _ _)) hu).cong
  intro x
  have h : ((S x).L.values (i x)).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun z => List.mem_toFinset.mpr ((S x).L.full _ z))
  rw [← List.sum_toFinset _ (List.nodup_dedup _),List.toFinset_dedup,h]

end Index.RingOps
end Holant.Oracle
