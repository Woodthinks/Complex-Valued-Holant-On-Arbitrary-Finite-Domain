import Holant.ClassicalWitnessedPairFrame
import Holant.ClassicalFiniteRetained
import Holant.ChannelFlagWordLabels

/-! A pure pair with two witnessed registers has a finite witnessed
form even if neither endpoint belongs to the least reached set. The
two physical copy witnesses are tested jointly on the exact paired
marginal. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Pauli.History

open Matrix Channel Cook.Directed Change Slot Slot.Hilbert Physical
open scoped Kronecker Classical

variable {C D X I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] [∀ i,Nonempty (B i)]
  {s : Finset I} [Nonempty s] {f : Config B → ℂ} {V : Matrix X (Config B) ℂ}
  {P : Placement C D X} {h : History S} {G : s → Type} [∀ i,Fintype (G i)] [∀ i,AddCommGroup (G i)]

theorem joint_batch_test (T : ∀ i : s, Projective (B i) (G i)) (H : Physical S) (hv : Vᴴ * V = 1)
    (hf : h.Has P (expand V (vecMulVec f (star f))))
    (hg : ∀ i : s, ∃ k : History S, k.Copies P (fun j => action (chart V i.val) ((T i).U j))) :
    (Projective.batch (D := fun i : s => B i) T).DensityTest (reduced f (Bundle.view B s)) := by
  let M := fun i : s => expand (lift (chart V i.val) ⊗ₖ lift (chart V i.val))
    (Register.control (T i).lineProjector (T i).lineProjector)
  have h1 (i : s) : ∃ k : History S, k.Has ((matrices P).pair (matrices P)) (M i) := by
    obtain ⟨k,hk⟩ := hg i
    exact ⟨k,(copied_iff _ _).mpr hk⟩
  obtain ⟨_,h0,h2⟩ := combine_all H M hf h1
  exact batch_test T H hv h0 h2

end Holant.Pauli.History

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly FiniteForm
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [DecidableEq D] [Nonempty D] {N : Sites S I (fun _ => D)} {W : N.Selection}
  {M : Menu} (K : W.Charts M) (F : W.Slots) (H : Pauli.Physical S)
  (hF : ∀ x (h : W.witnessed x), F x.1 x.2.1 x.2.2 = (K x.1).U x.2.1 x.2.2 h)
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ} {v : V} (a : W.LabelsAt v)

include H in
theorem witnessed_pair_iff (hf : ∀ v, Assembly.Available (N.P v) S (f v)) {c : ℂ}
    {hr : Change.Ready (c • W.ketAt f v a)} {i j : W.Positions v} (hb : hr.Bond i j) :
    W.witnessed (W.point v a i) ↔ W.witnessed (W.point v a j) := by
  have h := (W.reachable f H hf).2
  exact ⟨fun hi => h _ _ hi (.inr (.inr ⟨v,a,c,hr,i,j,hb,rfl,rfl⟩)),
    fun hj => h _ _ hj (.inr (.inr ⟨v,a,c,hr,j,i,hb.flip,rfl,rfl⟩))⟩

include H hF in
theorem witnessed_pair_form (hf : Assembly.Available (N.P v) S (f v)) {c : ℂ}
    (hr : Change.Ready (c • W.ketAt f v a)) {i j : W.Positions v}
    (Q : Change.Paired (c • W.ketAt f v a) i j)
    (hi : W.witnessed (W.point v a i)) (hj : W.witnessed (W.point v a j)) :
    let E : Matrix (W.Row v a i) (W.Row v a j) ℂ := Q.W
    ∃ z : ℂ,z ≠ 0 ∧ ∀ (u : W.Row v a i) (w : W.Row v a j), z *
      ((Plan.Viewed.rowFrame F v a i).val * E * (Plan.Viewed.rowFrame F v a j).valᵀ) u w ∈
      (FiniteForm.registered M (Fintype.card D) 2).values := by
  let s : Finset (W.Positions v) := {i,j}
  let _ : Nonempty s := ⟨pairFirst i j⟩
  have hm (x : s) : W.witnessed (W.point v a x.val) := by
    obtain ⟨x,hx⟩ := x
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hi
    obtain rfl := Finset.mem_singleton.mp hx
    exact hj
  let p (x : s) : W.keep v a := ⟨x.val,(W.keep_iff v a x.val).mpr (hm x)⟩
  let B (x : s) := here (packets K) v a (p x)
  let _ : ∀ x : s, AddCommGroup (Fin (B x).n) := fun x => (B x).group
  let T := fun x : s => (B x).T
  let U := fun x : s => Plan.Viewed.rowFrame F v a x.val
  let b := fun x : s => (K ⟨v,x.val.1⟩).c (a x.val.1) x.val.2 (hm x)
  have hLoc (x : s) : (T x).Located M (U x) (b x) := by
    have hu : U x = (K ⟨v,x.val.1⟩).U (a x.val.1) x.val.2 (hm x) := hF (W.point v a x.val) (hm x)
    rw [hu]
    exact (K ⟨v,x.val.1⟩).found _ _ _
  have hd (x : s) : Fintype.card (W.Row v a x.val) ≤ Fintype.card D :=
    (W.item ⟨v,x.val.1⟩).L.slot_le (a x.val.1) x.val.2
  have hTest : (Projective.batch (D := fun x : s => W.Row v a x.val) T).DensityTest
      (reduced (c • W.ketAt f v a) (Bundle.view (W.Row v a) s)) :=
    History.joint_batch_test (s := s) (V := W.localChart v a) T H ((Slot.Array.grid (W.grids v)).iso a)
      (W.ketAt_available H v a hf c) (fun x : s => project (packets K) v a H (p x))
  exact registered_pair_form (i := i) (j := j) (T := T) (F := U) hr Q hLoc hd hTest

end Holant.Pauli.Sites.Selection
