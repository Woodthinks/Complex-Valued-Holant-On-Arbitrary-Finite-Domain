import Holant.MachineRegisteredSeedBook

/-! All entries in a retained joint frame are fixed under the
Frobenius of its original field. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I] {d b : ℕ}
  {enc : X → Oracle.Word} {J R : X → Type}
  [∀ x,Field (J x)] [∀ x,Field (R x)] [∀ x,Algebra (J x) (R x)]
  {e : Index J} {l : Index R}
  {P : ∀ x,Fin b → Matrix D D (J x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (J x)}
  (A : Aligned d enc e P Q)

def FixedOver (n : X → ℕ) : Prop :=
  ∀ j,∀ x : Book.Active (fun x => P x j),
    (∀ a b,((A.books j).U x a b) ^ n x.val = (A.books j).U x a b) ∧
    (∀ a b,((A.books j).V x a b) ^ n x.val = (A.books j).V x a b)

local notation "P₁" => (fun (x : X) j => (P x j).map (algebraMap (J x) (R x)))
local notation "Q₁" => (fun (x : X) j i => (Q x j i).map (algebraMap (J x) (R x)))

omit [Fintype D] in
private theorem active_iff (x : X) (j : Fin b) :
    P x j ≠ 0 ↔ P₁ x j ≠ 0 := by
  apply not_congr
  constructor
  · intro zero
    change (P x j).map (algebraMap (J x) (R x)) = 0
    rw [zero]
    ext
    simp
  · intro zero
    exact Matrix.ext fun a b => (algebraMap (J x) (R x)).injective (by
      rw [Matrix.zero_apply,map_zero]
      exact congrArg (fun M : Matrix D D (R x) => M a b) zero)

variable (ext : Extension.Indexed enc e l)

def baseChange : Aligned d enc l P₁ Q₁ where
  active j := (A.active j).iff fun x => active_iff (P := P) (R := R) x j
  books j :=
    let r := fun x : Book.Active (fun x => P₁ x j) =>
      (⟨x.val,(active_iff (P := P) (R := R) x.val j).mpr x.property⟩ :
        Book.Active (fun x => P x j))
    (A.books j).baseChange r (ext.read Subtype.val (.identity _))

variable [∀ x,Fintype (J x)]

theorem baseChange_fixed :
    (A.baseChange ext).FixedOver (fun x => Fintype.card (J x)) := by
  intro j x
  let u : Book.Active (fun x => P x j) :=
    ⟨x.val,(active_iff (P := P) (R := R) x.val j).mpr x.property⟩
  have fixed (z : J x.val) : (algebraMap (J x.val) (R x.val) z) ^ Fintype.card (J x.val) =
      algebraMap (J x.val) (R x.val) z := by
    rw [← map_pow,FiniteField.pow_card]
  exact ⟨fun a b => fixed ((A.books j).U u a b),fun a b => fixed ((A.books j).V u a b)⟩

end Holant.Oracle.Chart.JointFrame.Aligned
