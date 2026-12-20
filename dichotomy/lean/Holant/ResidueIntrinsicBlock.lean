import Holant.ResidueIntrinsicRigid

/-! Product families supported on disjoint sets of slots. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} {α β : Type}

structure Block (L : Letters D J k free) (s : Finset I) (α : Type) where
  op : α → ∀ i,EndAt D k i
  rev : α → ∀ i,EndAt D k i
  left : ∀ a i,rev a i * op a i = 1
  away : ∀ a i,i ∉ s → op a i = 1
  valid : ∀ a,L.Valid (op a)
  vrev : ∀ a,L.Valid (rev a)
  unique : ∀ a b,(∀ i ∈ s,Scalar (rev a i * op b i)) → a = b

namespace Block
variable (M : Block L s α)

omit [Fintype I] [DecidableEq I] in
theorem other (a : α) (i : I) (off : i ∉ s) : M.rev a i = 1 := by
  have h := M.left a i
  rwa [M.away a i off,Matrix.mul_one] at h

omit [Fintype I] [DecidableEq I] in
theorem right (a : α) (i : I) : M.op a i * M.rev a i = 1 :=
  mul_eq_one_comm.mp (M.left a i)

def flip : Block L s α where
  op := M.rev
  rev := M.op
  left := M.right
  away := M.other
  valid := M.vrev
  vrev := M.valid
  unique a b h := by
    symm
    apply M.unique b a
    intro i hi
    obtain ⟨c,eq⟩ := h i hi
    exact ⟨c,by rw [← Matrix.mul_one (M.op a i),← M.left b i,
      ← Matrix.mul_assoc (M.op a i),eq,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
      M.left]⟩

def tensor (a : α) := Weyl.kron (M.op a)

theorem inverse (a : α) : M.flip.tensor a * M.tensor a = 1 := by
  change Weyl.kron (M.rev a) * Weyl.kron (M.op a) = 1
  rw [Weyl.kron_mul,show (fun i => M.rev a i * M.op a i) =
    (fun i => (1 : EndAt D k i)) from funext (M.left a),Weyl.kron_one]

def atLetter (L : Letters D J k free) (hj : free j) : Block L {j} (J j) where
  op := fun a => single j (L.U j a)
  rev := fun a => single j (L.V j a)
  left a i := by
    by_cases eq : i = j
    · subst i; rw [single_here,single_here,L.inverse]
    rw [single_else _ eq,single_else _ eq,Matrix.one_mul]
  away a i hi := single_else _ (by simpa using hi)
  valid := L.atom_valid hj
  vrev := L.inverse_valid hj
  unique a b h := L.distinct j hj _ _ (by simpa only [single_here] using h j (by simp))

def atWord (L : Letters D J k free) (hs : ∀ i ∈ s,free i) : Block L s (Choice L.id₀ s) where
  op := L.BasisWord s
  rev := L.BackWord s
  left w i := L.inverse i (w i).val
  away := supply_else _ _ L.unit
  valid := L.word_valid hs
  vrev := L.back_valid hs
  unique a b h := by
    funext i
    apply Subtype.ext
    by_cases hi : i ∈ s
    · exact L.distinct i (hs i hi) _ _ (h i hi)
    exact ((a i).property hi).trans ((b i).property hi).symm

end Block

end Holant.Oracle.Chart.Intrinsic
