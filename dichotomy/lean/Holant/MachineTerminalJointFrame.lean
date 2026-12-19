import Holant.MachineTerminalSectorFrames
import Holant.MachineMatSeek
import Holant.MachineRegisterGauge

/-! Recover one frame per sector by testing all its terminal slot
projectors simultaneously. A second fitting frame preserves precisely the
same matrix subspaces. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker

variable {D A I K : Type} [Fintype D] [Fintype A] [Field K]

def stack (U : Matrix D A K) (V : Matrix A D K) : Matrix (D × D) (A × A) K := U ⊗ₖ Vᵀ

omit [Fintype D] in
theorem stack_mul {E : Type} [Fintype E]
    (U : Matrix D A K) (V : Matrix A D K) (Y : Matrix A E K) (Z : Matrix E A K) :
    stack U V * stack Y Z = stack (U * Y) (Z * V) := by
  rw [stack,stack,stack,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul]

omit [Fintype A] in
theorem stack_one [DecidableEq A] : stack (1 : Matrix A A K) (1 : Matrix A A K) = 1 := by
  rw [stack,Matrix.transpose_one,Matrix.one_kronecker_one]

omit [Fintype D] in
theorem flat_stack (U : Matrix D A K) (M : Matrix A A K) (V : Matrix A D K) :
    flat (U * M * V) = stack U V *ᵥ flat M := by
  funext ⟨i,j⟩
  simp only [flat,Matrix.mul_apply,Finset.sum_mul,stack,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

variable [DecidableEq A]

structure Fits (P : Matrix D D K) (Q : I → Matrix (D × D) (D × D) K)
    (C : I → Matrix (A × A) (A × A) K) (U : Matrix D A K) (V : Matrix A D K) : Prop where
  project : U * V = P
  inverse : V * U = 1
  slots : ∀ i,Q i = stack U V * C i * stack V U

namespace Fits

variable {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {C : I → Matrix (A × A) (A × A) K} {U U' : Matrix D A K} {V V' : Matrix A D K}

theorem pull (h : Fits P Q C U V) (i : I) : stack V U * Q i * stack U V = C i := by
  have inverse : stack V U * stack U V = 1 := by rw [stack_mul,h.inverse,stack_one]
  calc
    _ = (stack V U * stack U V) * C i * (stack V U * stack U V) := by
      rw [h.slots i]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [inverse,Matrix.one_mul,Matrix.mul_one]

theorem change_inverse (h : Fits P Q C U V) (g : Fits P Q C U' V') :
    (V' * U) * (V * U') = 1 ∧ (V * U') * (V' * U) = 1 := by
  constructor
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc V' U V,h.project,← g.project,
      Matrix.mul_assoc V' _ U',Matrix.mul_assoc U' V' U',g.inverse,Matrix.mul_one,g.inverse]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc V U' V',g.project,← h.project,
      Matrix.mul_assoc V _ U,Matrix.mul_assoc U V U,h.inverse,Matrix.mul_one,h.inverse]

theorem change_slots (h : Fits P Q C U V) (g : Fits P Q C U' V') (i : I) :
    stack (V' * U) (V * U') * C i * stack (V * U') (V' * U) = C i := by
  have l := stack_mul V' U' U V
  have r := stack_mul V U U' V'
  calc
    _ = stack V' U' * (stack U V * C i * stack V U) * stack U' V' := by
      rw [← l,← r]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h.slots i,g.pull i]

theorem carries_slot (h : Fits P Q C U V) (g : Fits P Q C U' V') (i : I)
    {M : Matrix A A K} (fixed : C i *ᵥ flat M = flat M) :
    C i *ᵥ flat ((V' * U) * M * (V * U')) = flat ((V' * U) * M * (V * U')) := by
  let X := stack (V' * U) (V * U')
  let Y := stack (V * U') (V' * U)
  have yx : Y * X = 1 := by unfold Y X; rw [stack_mul,(h.change_inverse g).2,stack_one]
  have co : C i * X = X * C i := by
    calc
      _ = (X * C i * Y) * X := congrArg (· * X) (h.change_slots g i).symm
      _ = _ := by rw [Matrix.mul_assoc (X * C i),yx,Matrix.mul_one]
  rw [flat_stack,Matrix.mulVec_mulVec,co,← Matrix.mulVec_mulVec,fixed]

end Fits

section Search

variable {X : Type} {enc : X → Word} {L : X → Type} [∀ x, Field (L x)]
  {e : Index L} [Fintype I]
  {P : ∀ x, Matrix D D (L x)} {Q : ∀ x, I → Matrix (D × D) (D × D) (L x)}
  {C : ∀ x, I → Matrix (A × A) (A × A) (L x)}

private def left {L : Type} (M : Matrix (D ⊕ A) (D ⊕ A) L) : Matrix D A L :=
  M.submatrix Sum.inl Sum.inr

private def right {L : Type} (M : Matrix (D ⊕ A) (D ⊕ A) L) : Matrix A D L :=
  M.submatrix Sum.inr Sum.inl

private def pack {L : Type} [Zero L] (U : Matrix D A L) (V : Matrix A D L) :
    Matrix (D ⊕ A) (D ⊕ A) L
  | .inl i, .inr j => U i j
  | .inr i, .inl j => V i j
  | _, _ => 0

/-- Test a candidate chart against the terminal matrices themselves. The
existence argument and the choice of computing field are independent of
the search, so this single program serves all shapes on a fixed stratum. -/
theorem recover (ops : e.RingOps false (fun _ => True) enc)
    (readP : MatRead enc e P) (readQ : ∀ i, MatRead enc e (fun x => Q x i))
    (canonical : ∀ i, MatRead enc e (fun x => C x i))
    (existsChart : ∀ x, ∃ U V, Fits (P x) (Q x) (C x) U V) :
    ∃ (U : ∀ x, Matrix D A (L x)) (V : ∀ x, Matrix A D (L x)),
      MatRead enc e U ∧ MatRead enc e V ∧ ∀ x,Fits (P x) (Q x) (C x) (U x) (V x) := by
  let test (x : X) (Z : Matrix (D ⊕ A) (D ⊕ A) (L x)) := Fits (P x) (Q x) (C x) (left Z) (right Z)
  have callable : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (Z : ∀ y, Matrix (D ⊕ A) (D ⊕ A) (L (r y))),
      Computes code (fun y => enc (r y)) → MatRead code (e.pull r) Z →
      Tests code (fun y => test (r y) (Z y)) := by
    intro Y code r Z hr hz
    let g := ops.read r hr
    have U : MatRead code (e.pull r) (fun y => left (Z y)) := fun i j => hz (.inl i) (.inr j)
    have V : MatRead code (e.pull r) (fun y => right (Z y)) := fun i j => hz (.inr i) (.inl j)
    have project := (MatRead.mul g U V).eq (readP.read r hr)
    have inverse := (MatRead.mul g V U).eq (MatRead.one g A)
    have slots := Known.all fun i => (readQ i |>.read r hr).eq
      (MatRead.mul g (MatRead.mul g (MatRead.pair g U V.tr) ((canonical i).read r hr))
        (MatRead.pair g V U.tr))
    exact ((project.and inverse).and slots).iff fun _ =>
      ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.project,h.inverse⟩,h.slots⟩⟩
  have live (x : X) : ∃ Z,test x Z := by
    obtain ⟨U,V,h⟩ := existsChart x
    exact ⟨pack U V,h⟩
  obtain ⟨Z,hZ,ok⟩ := MatRead.choose ops test callable live
  exact ⟨fun x => left (Z x),fun x => right (Z x),
    fun i j => hZ (.inl i) (.inr j),fun i j => hZ (.inr i) (.inl j),ok⟩

end Search
end Holant.Oracle.Chart.JointFrame
