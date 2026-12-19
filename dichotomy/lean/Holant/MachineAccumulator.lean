import Holant.MachineTuples
import Holant.MachineSubindex

/-! Iteration whose accumulator takes polynomially many possible values. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index
variable {X Y : Type} {A B : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word}
variable (e : Index A)

theorem scan {n : X → ℕ} (s : ∀ x, ℕ → A x) (h : e.Clock ε ok enc)
    (hn : Unary ε ok enc n) (hs : e.Item ε ok enc (fun x => s x 0))
    (step : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → ℕ),
      (∀ y, k y < n (a y)) → Builds ε ok code (fun y => enc (a y)) →
      Unary ε ok code k → (e.pull a).Item ε ok code (fun y => s (a y) (k y)) →
      (e.pull a).Item ε ok code (fun y => s (a y) (k y + 1))) :
    e.Item ε ok enc (fun x => s x (n x)) := by
  refine Builds.scan (fun x i => Encoding.unary (e.slot x (s x i)).val) hn hs
    (fun a k hk ha ht hq => step a k hk ha ht hq) h.size ?_
  intro x i _
  simp [Encoding.unary]

theorem iterate {n : X → ℕ} (f : ∀ x, A x → A x)
    (h : e.Clock ε ok enc) (hn : Unary ε ok enc n)
    {s : ∀ x, A x} (hs : e.Item ε ok enc s)
    (step : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (v : ∀ y, A (a y)),
      Builds ε ok code (fun y => enc (a y)) → (e.pull a).Item ε ok code v →
      (e.pull a).Item ε ok code (fun y => f (a y) (v y))) :
    e.Item ε ok enc (fun x => (f x)^[n x] (s x)) := by
  refine e.scan (fun x i => (f x)^[i] (s x)) h hn hs ?_
  intro Y code a k _ ha _ hv
  exact (step a _ ha hv).cong (fun _ => (Function.iterate_succ_apply' _ _ _).symm)

def seq (x : X) := List.ofFn (e.slot x).symm

theorem fold {d : Index B} (f : ∀ x, A x → B x → A x) (h : e.Clock ε ok enc)
    (g : d.Clock ε ok enc) {s : ∀ x, A x} (hs : e.Item ε ok enc s)
    (step : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (v : ∀ y, A (a y)) (w : ∀ y, B (a y)),
      Builds ε ok code (fun y => enc (a y)) → (e.pull a).Item ε ok code v →
      (d.pull a).Item ε ok code w → (e.pull a).Item ε ok code (fun y => f (a y) (v y) (w y))) :
    e.Item ε ok enc (fun x => (d.seq x).foldl (f x) (s x)) := by
  let acc := fun x i => ((d.seq x).take i).foldl (f x) (s x)
  have init : e.Item ε ok enc (fun x => acc x 0) := hs.cong (fun _ => by simp [acc])
  refine (e.scan acc h g init ?_).cong (fun x => ?_)
  · intro Y code a k hk ha ht hv
    let w := fun y => (d.slot (a y)).symm ⟨k y,hk y⟩
    have hw : (d.pull a).Item ε ok code w := ht.cong (fun y =>
      congrArg Fin.val ((d.slot (a y)).apply_symm_apply ⟨k y,hk y⟩).symm)
    apply (step a _ w ha hv hw).cong
    intro y
    have b : k y < (d.seq (a y)).length := by simpa [seq] using hk y
    unfold acc
    rw [← List.take_concat_get' _ _ b]
    simp [seq,w]
  · simp [acc,show d.length x = (d.seq x).length by simp [seq]]

end Holant.Oracle.Index
