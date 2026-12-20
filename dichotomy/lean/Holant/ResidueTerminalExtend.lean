import Holant.ResidueTerminalProjectors
import Holant.ResidueTerminalRouteGuard
import Holant.MachineFieldExtension

/-! Keep the terminal head and slot labels fixed while extending the
coefficient field used for the joint frame search. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Descent Many.Restart Pauli Pauli.Sites.Scan
open Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J Q : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,Algebra (J x) (Q x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J} {q : Index Q}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (extension : Extension.Indexed enc l q)
  (η : ∀ x,Q x →ₐ[K x] Ω x)
  (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)
  (tower : ∀ x a,algebraMap (J x) (Q x) (algebraMap (K x) (J x) a) = algebraMap (K x) (Q x) a)

include extension in
omit [Fintype D] [Nonempty D] [(x : X) → Fintype (J x)] [(x : X) → Algebra (K x) (J x)] [(x : X) → Fintype (Q x)] [(x : X) → Algebra (K x) (Q x)] in
private theorem read_map {A B : Type} {R : ∀ w : Head,Matrix A B (J w.1)}
    (h : MatRead ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) R) :
    MatRead ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
      (fun w => (R w).map (algebraMap (J w.1) (Q w.1))) := by
  intro i j
  exact extension.embed Sigma.fst (fun w => R w i j) (Data.wireIndex S).origin (h i j)

private def usedMap (w : Head) :
    Cut.Used (fun j => (heads.P w j).map (algebraMap (J w.1) (Q w.1))) ≃ Cut.Used (heads.P w) where
  toFun j := ⟨j.val,fun h => j.property (by
    change (heads.P w j.val).map (algebraMap (J w.1) (Q w.1)) = 0
    rw [h]
    ext a b
    simp)⟩
  invFun j := ⟨j.val,fun h => j.property (Matrix.ext fun a b =>
    (algebraMap (J w.1) (Q w.1)).injective (by
      have t := congrFun (congrFun h a) b
      simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using t))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def extend : TerminalProjectors (l := q) model scan η where
  P w j := (heads.P w j).map (algebraMap (J w.1) (Q w.1))
  R w j i := (heads.R w j i).map (algebraMap (J w.1) (Q w.1))
  tag w := (usedMap heads w).trans (heads.tag w)
  pRead j := read_map extension (heads.pRead j)
  rRead j i := read_map extension (heads.rRead j i)
  padded w := (heads.padded w).lifted (algebraMap (J w.1) (Q w.1))
  scalar w j := by
    let old : Cut.Used (heads.P w) := usedMap heads w j
    obtain ⟨A,hA,eq⟩ := heads.scalar w old
    refine ⟨A,hA,?_⟩
    rw [Matrix.map_map]
    exact (Matrix.ext fun i j => agrees w.1 _).trans eq
  matrix w j i := by
    let old : Cut.Used (heads.P w) := usedMap heads w j
    obtain ⟨A,hA,eq⟩ := heads.matrix w old i
    refine ⟨A,hA,?_⟩
    rw [Matrix.map_map]
    exact (Matrix.ext fun i j => agrees w.1 _).trans eq
  total w := by
    ext i j
    have h := congrFun (congrFun (heads.total w) i) j
    simp only [Matrix.sum_apply, Matrix.map_apply] at h ⊢
    rw [← map_sum,h]
    exact tower w.1 _

omit [(x : X) → Fintype (J x)] [(x : X) → Fintype (Q x)] in
/-- Guarding before or after extension gives the same numbered slot,
including the zero matrices assigned to padding. -/
theorem extend_guardedSlot (w : Head) (j i : Fin d) :
    (heads.extend extension η agrees tower).guardedSlot w j i =
      (heads.guardedSlot w j i).map (algebraMap (J w.1) (Q w.1)) := by
  unfold guardedSlot routeCount extend
  split <;> simp

omit [(x : X) → Fintype (J x)] [(x : X) → Fintype (Q x)] in
theorem extend_routeTable (x : X) (wire : (S x).C) (j i : Fin d) :
    (heads.extend extension η agrees tower).routeTable x wire j i =
      (heads.routeTable x wire j i).map (algebraMap (J x) (Q x)) :=
  heads.extend_guardedSlot extension η agrees tower ⟨x,wire⟩ j i

end Holant.Oracle.Modular.TerminalProjectors

namespace Holant.Oracle.Modular
open scoped Classical

variable {X : Type} {K J Q Ω : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (J x)] [∀ x,Field (Q x)] [∀ x,Field (Ω x)]
  [∀ x,Algebra (K x) (J x)] [∀ x,Algebra (K x) (Q x)] [∀ x,Algebra (J x) (Q x)]
  [∀ x,Algebra (K x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Q x)]
  [∀ x,IsAlgClosed (Ω x)] [∀ x,Fintype (Q x)]

/-- Extend the chosen embedding of the head field to the larger
computing field while retaining its original ground-field action. -/
theorem lift_terminal_extension (θ : ∀ x,J x →ₐ[K x] Ω x) :
    ∃ η : ∀ x,Q x →ₐ[K x] Ω x,
      ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a := by
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  let _ (x : X) : IsScalarTower (K x) (J x) (Ω x) :=
    IsScalarTower.of_algebraMap_eq (fun a => ((θ x).commutes a).symm)
  let lift (x : X) : Q x →ₐ[J x] Ω x := IsAlgClosed.lift
  refine ⟨fun x => (lift x).restrictScalars (K x),?_⟩
  intro x a
  exact (lift x).commutes a

end Holant.Oracle.Modular
