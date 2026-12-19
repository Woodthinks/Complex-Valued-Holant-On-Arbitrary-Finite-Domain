import Holant.MachineFiniteExtend
import Holant.MachineWeylReindex
import Holant.MachineCutMany

/-!
# Transporting a recovered chart to the machine indices
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {D E I G B k : Type} [Fintype D] [Fintype E] [Field k]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup B]
  (e : E ≃ D) {d : ℕ}

def reframe (e : E ≃ D) (P : I → Matrix (D × D) (D × D) k) (i : I) :=
  (P i).submatrix (e.prodCongr e) (e.prodCongr e)

variable {P : I → Matrix (D × D) (D × D) k}

theorem cut_reframe (h : Cut P) : Cut (reframe e P) := by
  refine ⟨fun i => ?_,fun i j hne => ?_,fun i hi => ?_⟩
  · rw [reframe,Matrix.submatrix_mul_equiv,h.idem]
  · rw [reframe,reframe,Matrix.submatrix_mul_equiv,h.orth _ _ hne]
    rfl
  apply h.live i
  ext a b
  obtain ⟨x,rfl⟩ := (e.prodCongr e).surjective a
  obtain ⟨y,rfl⟩ := (e.prodCongr e).surjective b
  exact congrFun (congrFun hi x) y

omit [Fintype D] [Fintype E] in
theorem copy_reframe [Fintype I] :
    Cut.copy (reframe e P) =
      let f := (e.prodCongr e).prodCongr (e.prodCongr e)
      (Cut.copy P).submatrix f f := by
  ext
  simp only [Cut.copy,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,reframe]
  rfl

variable [DecidableEq D] [DecidableEq E]
  {X : Matrix D G k} {Y : Matrix G D k} {c : Characters G B k}

theorem Coordinates.reframe (h : Coordinates P X Y c) :
    Coordinates (Weyl.reframe e P) (X.submatrix e id) (Y.submatrix id e) c := by
  refine ⟨?_,?_,fun a b => ?_⟩
  · rw [show X.submatrix e id * Y.submatrix id e = (X * Y).submatrix e e by rfl, h.forward]
    ext i j
    simp [Matrix.one_apply]
  · rw [Matrix.submatrix_mul_equiv,h.inverse,Matrix.submatrix_id_id]
  obtain ⟨i,hi⟩ := h.line a b
  refine ⟨i,?_⟩
  have v : X.submatrix e id * c.action a b * Y.submatrix id e =
      (X * c.action a b * Y).submatrix e e := by
    ext
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
  rw [v]
  exact reindexed_line e hi

theorem Applicable.reframe (h : Applicable d P) : Applicable d (Weyl.reframe e P) := by
  obtain ⟨A,L,_,_,_,_,_,ha,hl,u,v,t,hf⟩ := h
  exact ⟨A,L,_,_,_,_,_,ha,hl,_,_,_,hf.reframe e⟩

def Table.reframe (e : E ≃ D) (t : Table d D k) : Table d E k where
  tag := t.tag
  U := t.U.submatrix e id
  V := t.V.submatrix id e
  P := t.P

theorem Table.Fits.reframe {t : Table d D k} (h : t.Fits P) :
    (t.reframe e).Fits (Weyl.reframe e P) :=
  Coordinates.reframe e h

end Holant.Oracle.Chart.Weyl
