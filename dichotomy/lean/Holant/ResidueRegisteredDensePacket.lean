import Holant.MachineRegisteredCopyRecover

/-! Recover a line permutation on the actual packet alphabet.
All calls to one point use the same order, including repeated calls. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Cut
open Matrix Oracle.Book
open scoped Classical

variable {X H : Type} [Fintype H] [DecidableEq H]
  {enc : X → Word} {K L Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (L x)] [∀ x,Fintype (L x)] [∀ x,Algebra (K x) (L x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] {e : Index K} {f : Index L} {m : ℕ}


theorem recover_numbered_copy (extension : Extension.Indexed enc e f)
    (θ : ∀ x,L x →ₐ[K x] Ω x)
    (n : X → ℕ) (size : ∀ x,n x ≤ m)
    (degree : ∀ x,m.factorial ∣ Module.finrank (K x) (L x))
    {M : ∀ x,Matrix (H × H) (H × H) (K x)} (readM : MatRead enc e M)
    {Q : ∀ x,Fin (n x) → Matrix H H (Ω x)} (cut : ∀ x,Cut (Q x))
    (copy : ∀ x,(algebraMap (K x) (Ω x)).mapMatrix (M x) = Cut.copy (Q x)) :
    ∃ (order : ∀ x,Equiv.Perm (Fin (n x))) (line : ∀ x,Fin (n x) → Matrix H H (L x)),
      (∀ x i,(θ x).toRingHom.mapMatrix (line x i) = Q x (order x i)) ∧
      ∀ {Y : Type} {source : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes source (fun y => enc (r y)) → Counts source (fun y => (i y).val) →
        MatRead source (f.pull r) (fun y => line (r y) (i y)) := by
  have bound : ∀ x,Fintype.card (Fin (n x)) ≤ m := fun x => (Fintype.card_fin _).trans_le (size x)
  obtain ⟨P,read,labels,answers⟩ := recover_dense_copy extension θ bound degree readM cut copy
  choose names correct using answers
  have length (x : X) : n x = (denseLabels P x).length := by
    simpa using Fintype.card_congr (names x).symm
  let index (x : X) := finCongr (length x)
  let select (x : X) (i : Fin (n x)) := denseSelect P x (index x i)
  refine ⟨fun x => (index x).trans (names x),fun x i => P x (select x i),
    fun x i => correct x (index x i),?_⟩
  intro Y source r i hr hi a b
  have number : Counts source (fun y => (index (r y) (i y)).val) := hi
  have selected := ((labels.read r hr).getIndex number).finite
  by_cases hm : m = 0
  · exact (extension.field.zero.read r hr).cong fun y =>
      ((select (r y) (i y)).isLt.not_ge (hm.le.trans (Nat.zero_le _))).elim
  let _ : NeZero m := ⟨hm⟩
  exact Index.Item.selectKnown (fun y => select (r y) (i y))
    (fun y j => P (r y) j a b) (Unary.asFin selected) (fun j => (read j a b).read r hr)

end Holant.Oracle.Chart.Cut
