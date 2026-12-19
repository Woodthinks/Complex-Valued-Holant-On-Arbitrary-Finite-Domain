import Holant.MachineRingOps

/-! Sums and products of a variable number of ring elements. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index.RingOps

variable {X : Type} {A B : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {e : Index A} [∀ x, CommRing (A x)] (r : e.RingOps ε ok enc)
variable {d : Index B} [∀ x, Fintype (B x)] {f : ∀ x, B x → A x}
include r

theorem sum (h : d.Clock ε ok enc)
    (hf : (e.pull Sigma.fst).Item ε ok (d.inspect enc) (fun y => f y.1 y.2)) :
    e.Item ε ok enc (fun x => ∑ i, f x i) := by
  refine (e.fold (d := d) (fun x u i => u + f x i) r.clock h r.zero ?_).cong (fun x => ?_)
  · intro Y code a v w ha hv hw
    exact r.plus a ha hv (hf.read (fun y => ⟨a y,w y⟩) (d.call ha hw))
  · have m : ((d.seq x).map (f x)).sum = ∑ i, f x i := by
      rw [seq,List.map_ofFn,Fin.sum_ofFn]
      exact (d.slot x).symm.sum_comp (f x)
    simpa only [List.sum_eq_foldl,List.foldl_map] using m

theorem sum_fixed {J : Type} [Fintype J] {g : ∀ x, J → A x}
    (hg : ∀ i, e.Item ε ok enc (fun x => g x i)) :
    e.Item ε ok enc (fun x => ∑ i, g x i) := by
  classical
  suffices ∀ t : Finset J, e.Item ε ok enc (fun x => ∑ i ∈ t, g x i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using r.zero
  | @insert a t ha ih => simpa [ha] using r.add (hg a) ih

theorem prod (h : d.Clock ε ok enc)
    (hf : (e.pull Sigma.fst).Item ε ok (d.inspect enc) (fun y => f y.1 y.2)) :
    e.Item ε ok enc (fun x => ∏ i, f x i) := by
  refine (e.fold (d := d) (fun x u i => u * f x i) r.clock h r.one ?_).cong (fun x => ?_)
  · intro Y code a v w ha hv hw
    exact r.times a ha hv (hf.read (fun y => ⟨a y,w y⟩) (d.call ha hw))
  · have m : ((d.seq x).map (f x)).prod = ∏ i, f x i := by
      rw [seq,List.map_ofFn,Fin.prod_ofFn]
      exact (d.slot x).symm.prod_comp (f x)
    simpa only [List.prod_eq_foldl,List.foldl_map] using m

theorem prod_fixed {J : Type} [Fintype J] {g : ∀ x, J → A x}
    (hg : ∀ i, e.Item ε ok enc (fun x => g x i)) :
    e.Item ε ok enc (fun x => ∏ i, g x i) := by
  classical
  suffices ∀ t : Finset J, e.Item ε ok enc (fun x => ∏ i ∈ t, g x i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using r.one
  | @insert a t ha ih => simpa [ha] using r.mul (hg a) ih

end Holant.Oracle.Index.RingOps
