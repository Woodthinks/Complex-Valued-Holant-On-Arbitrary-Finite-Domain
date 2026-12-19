import Holant.MachineTerminalCanonicalSlots
import Holant.MachineRouteDoubleCorner
import Holant.MachineRouteTerminalTables
import Holant.MachineTransitionOverfield

/-! Construct a physical matrix-space visit from a native pure pair
and reciprocal slot frames read at the terminal scan. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer

open Matrix Chart Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A B K : Type} [Fintype X] [Fintype A] [Fintype B] [Field K]

structure SlotLift (P : Matrix X X K) (A : Type) [Fintype A] where
  U : Matrix X (A × A) K
  V : Matrix (A × A) X K
  project : U * V = P
  inverse : V * U = 1

namespace SlotLift

variable {P Q : Matrix X X K} (s : SlotLift P A) (t : SlotLift Q B)

def bridge (M : Matrix A B K) (N : Matrix B A K) : Matrix X X K :=
  s.U * between M N * t.V

theorem bridge_reciprocal (M : Matrix A B K) (N : Matrix B A K)
    (mn : M * N = 1) (nm : N * M = 1) :
    Pure P Q (s.bridge t M N) (t.bridge s N M) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [bridge,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc t.V t.U,t.inverse,Matrix.one_mul]
    rw [← Matrix.mul_assoc (between M N),between_reciprocal N M mn,Matrix.one_mul,s.project]
  · simp only [bridge,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul]
    rw [← Matrix.mul_assoc (between N M),between_reciprocal M N nm,Matrix.one_mul,t.project]
  · conv => lhs; lhs; rw [← s.project]
    simp only [bridge,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul]
  · conv => lhs; lhs; rw [← t.project]
    simp only [bridge,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc t.V t.U,t.inverse,Matrix.one_mul]

theorem pure_step (hp : Support P) (hq : Support Q) (M : Matrix A B K) (N : Matrix B A K)
    (mn : M * N = 1) (nm : N * M = 1) :
    Step P Q (s.bridge t M N) (C (s.bridge t M N) (t.bridge s N M)) True :=
  ⟨hp,hq,fun _ => ⟨t.bridge s N M,s.bridge_reciprocal t M N mn nm,rfl⟩,fun h => (h trivial).elim⟩

omit [Fintype B] in
def reindex {Y : Type} [Fintype Y] (e : Y ≃ X) : SlotLift (P.submatrix e e) A where
  U := s.U.submatrix e id
  V := s.V.submatrix id e
  project := by
    change s.U.submatrix e (Equiv.refl (A × A)) * s.V.submatrix (Equiv.refl (A × A)) e = _
    rw [Matrix.submatrix_mul_equiv,s.project]
  inverse := by
    change s.V.submatrix (Equiv.refl (A × A)) e * s.U.submatrix e (Equiv.refl (A × A)) = 1
    rw [Matrix.submatrix_mul_equiv,s.inverse,Matrix.submatrix_one_equiv]

end SlotLift

section Read

variable {Y : Type} {enc : Y → Oracle.Word} {L : Y → Type} [∀ y, Field (L y)]
  {e : Index L} (ops : e.RingOps false (fun _ => True) enc)
  {P Q : ∀ y,Matrix X X (L y)} {s : ∀ y,SlotLift (P y) A} {t : ∀ y,SlotLift (Q y) B}
  {M : ∀ y,Matrix A B (L y)} {N : ∀ y,Matrix B A (L y)}

include ops in
theorem read_native_inverse (m : MatRead enc e M)
    (unit : ∀ y, ∃ T : Matrix B A (L y), M y * T = 1 ∧ T * M y = 1) :
    ∃ T : ∀ y,Matrix B A (L y), MatRead enc e T ∧ ∀ y, M y * T y = 1 ∧ T y * M y = 1 := by
  apply MatRead.choose ops (fun y T => M y * T = 1 ∧ T * M y = 1) _ unit
  intro Z code r T hr ht
  let g := ops.read r hr
  let hm := m.read r hr
  exact ((MatRead.mul g hm ht).eq (MatRead.one g A)).and
    ((MatRead.mul g ht hm).eq (MatRead.one g B))

omit [Fintype X] in
theorem native_inverse_descends {L₀ : Type} [Field L₀] [Algebra K L₀]
    {M : Matrix A B K} {T : Matrix B A L₀}
    (right : M.map (algebraMap K L₀) * T = 1) (left : T * M.map (algebraMap K L₀) = 1) :
    ∃ N : Matrix B A K, M * N = 1 ∧ N * M = 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L₀) ≠ 0)
  have one (C : Type) : (1 : Matrix C C L₀).map f = 1 := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.map_apply,Matrix.one_apply,h,hf]
  have r := congrArg (fun Z : Matrix A A L₀ => Z.map f) right
  have l := congrArg (fun Z : Matrix B B L₀ => Z.map f) left
  rw [Supported.pull_left,one] at r
  rw [Supported.pull_right,one] at l
  exact ⟨T.map f,r,l⟩

include ops in
theorem read_native_inverse_overfield {Ω₀ : Y → Type} [∀ y,Field (Ω₀ y)] [∀ y,Algebra (L y) (Ω₀ y)]
    (m : MatRead enc e M)
    (unit : ∀ y, ∃ T : Matrix B A (Ω₀ y), (M y).map (algebraMap (L y) (Ω₀ y)) * T = 1 ∧
      T * (M y).map (algebraMap (L y) (Ω₀ y)) = 1) :
    ∃ T : ∀ y,Matrix B A (L y), MatRead enc e T ∧ ∀ y, M y * T y = 1 ∧ T y * M y = 1 := by
  apply read_native_inverse ops m
  intro y
  obtain ⟨T,hr,hl⟩ := unit y
  exact native_inverse_descends hr hl

include ops in
theorem SlotLift.bridge_read (left : MatRead enc e (fun y => (s y).U)) (right : MatRead enc e (fun y => (t y).V))
    (m : MatRead enc e M) (n : MatRead enc e N) : MatRead enc e (fun y => (s y).bridge (t y) (M y) (N y)) := by
  have b : MatRead enc e (fun y => between (M y) (N y)) := fun a c => ops.mul (m a.1 c.1) (n c.2 a.2)
  exact MatRead.mul ops (MatRead.mul ops left b) right

variable {b d : ℕ} [NeZero d]
  {P₀ Q₀ : ∀ y,Matrix (Fin d) (Fin d) (L y)} {s₀ : ∀ y,SlotLift (P₀ y) A} {t₀ : ∀ y,SlotLift (Q₀ y) B}

include ops in
theorem SlotLift.native_visit_tape {active pure : Y → Bool} (ha : Tests enc active) (ht : Tests enc pure)
    {i j : Y → Fin b} (hi : Tape enc (fun _ => Tape.number) i) (hj : Tape enc (fun _ => Tape.number) j)
    (p : MatRead enc e P₀) (q : MatRead enc e Q₀)
    (su : MatRead enc e (fun y => (s₀ y).U)) (sv : MatRead enc e (fun y => (s₀ y).V))
    (tu : MatRead enc e (fun y => (t₀ y).U)) (tv : MatRead enc e (fun y => (t₀ y).V))
    (m : MatRead enc e M) (n : MatRead enc e N) :
    Tape enc (fun y => Tape.opt (keyCode (e.scalar y)))
      (fun y => routeVisitKey (active y) (pure y) (i y) (j y) (P₀ y) (Q₀ y)
        ((s₀ y).bridge (t₀ y) (M y) (N y)) ((t₀ y).bridge (s₀ y) (N y) (M y))) :=
  read_route_visit_key ops ha ht hi hj p q (SlotLift.bridge_read ops su tv m n) (SlotLift.bridge_read ops tu sv n m)

end Read
end Holant.Oracle.Transfer

namespace Holant.Oracle.Chart.JointFrame

open Matrix Weyl Chart.Transfer Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (Word A) K} {V : Matrix (Word A) D K}

def Fits.routeSlot (h : Fits P Q canonicalSlot U V) (i : I) (unit : (Fintype.card (Rest A i) : K) ≠ 0) :
    SlotLift (Q i) (A i) where
  U := stack U V * slotEmbedding i
  V := slotReadback i * stack V U
  project := by
    rw [h.slots i,canonicalSlot]
    simp only [Matrix.mul_assoc]
  inverse := by
    have gram : slotReadback (A:=A) (K:=K) i * slotEmbedding (A:=A) (K:=K) i = 1 := by
      rw [slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,inv_mul_cancel₀ unit,one_smul]
    have middle : stack V U * stack U V = 1 := by rw [stack_mul,h.inverse,stack_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stack V U) (stack U V),middle,Matrix.one_mul,gram]

variable {Y : Type} {enc : Y → Oracle.Word} {L : Y → Type} [∀ y, Field (L y)]
  {e : Index L} {P₀ : ∀ y,Matrix D D (L y)} {Q₀ : ∀ y,I → Matrix (D × D) (D × D) (L y)}
  {U₀ : ∀ y,Matrix D (Word A) (L y)} {V₀ : ∀ y,Matrix (Word A) D (L y)}

theorem Fits.routeSlot_read (h : ∀ y,Fits (P₀ y) (Q₀ y) canonicalSlot (U₀ y) (V₀ y))
    (ops : e.RingOps false (fun _ => True) enc) (u : MatRead enc e U₀) (v : MatRead enc e V₀)
    (i : I) (unit : ∀ y,(Fintype.card (Rest A i) : L y) ≠ 0) :
    MatRead enc e (fun y => ((h y).routeSlot i (unit y)).U) ∧
      MatRead enc e (fun y => ((h y).routeSlot i (unit y)).V) :=
  by
    have fst : MatRead enc e (fun y => stack (U₀ y) (V₀ y)) := fun x y => ops.mul (u x.1 y.1) (v y.2 x.2)
    have snd : MatRead enc e (fun y => stack (V₀ y) (U₀ y)) := fun x y => ops.mul (v x.1 y.1) (u y.2 x.2)
    exact ⟨MatRead.mul ops fst (slot_embedding_read (A:=A) ops i),MatRead.mul ops (slot_readback_read (A:=A) ops i) snd⟩

end Holant.Oracle.Chart.JointFrame
