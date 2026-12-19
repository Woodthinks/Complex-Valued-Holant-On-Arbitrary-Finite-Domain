import Holant.PackedActiveFrames
import Holant.MachineCutPad

/-! Split the original contraction along the sectors read from terminal
pages. The active alphabet can vary from wire to wire. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Cut
open Matrix
open scoped Classical

variable {I D K : Type} [Fintype I] [Fintype D] [Field K]
  {B : I → Type} [∀ i, Fintype (B i)]

def joinRead (U : ∀ j, Matrix D (B j) K) : Matrix D (Σ j,B j) K :=
  fun a i => U i.1 a i.2

def joinWrite (V : ∀ j, Matrix (B j) D K) : Matrix (Σ j,B j) D K :=
  fun i a => V i.1 i.2 a

omit [Fintype D] in
theorem join_projector (P : I → Matrix D D K) (U : ∀ j, Matrix D (B j) K)
    (V : ∀ j, Matrix (B j) D K) (uv : ∀ j, U j * V j = P j) :
    joinRead U * joinWrite V = ∑ j, P j := by
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_sigma,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun m : Matrix D D K => m a b) (uv j)

omit [Fintype I] in
theorem join_inverse {P : I → Matrix D D K} (padded : Padded P) (U : ∀ j, Matrix D (B j) K)
    (V : ∀ j, Matrix (B j) D K) (uv : ∀ j, U j * V j = P j) (vu : ∀ j, V j * U j = 1) :
    joinWrite V * joinRead U = 1 := by
  have left (i : I) : V i * P i = V i := by rw [← uv,← Matrix.mul_assoc,vu,Matrix.one_mul]
  have right (i : I) : P i * U i = U i := by rw [← uv,Matrix.mul_assoc,vu,Matrix.mul_one]
  have cross (i j : I) (ne : i ≠ j) : V i * U j = 0 := by
    calc
      V i * U j = (V i * P i) * (P j * U j) := by rw [left,right]
      _ = (V i * (P i * P j)) * U j := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [padded.orth i j ne,Matrix.mul_zero,Matrix.zero_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  change (V i * U j) a b = (1 : Matrix (Σ i,B i) (Σ i,B i) K) ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    rw [vu]
    simp only [Matrix.one_apply,Sigma.mk.inj_iff,heq_eq_eq,true_and]
  · rw [cross i j h,Matrix.zero_apply,Matrix.one_apply,ite_eq_right (fun e => h (congrArg Sigma.fst e))]

end Holant.Oracle.Chart.Cut

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {D L : Type} [Fintype D] [Field L] (d : Data D) (θ : d.K →+* L)
  {J : d.C → Type} [∀ e, Fintype (J e)] {B : ∀ e, J e → Type} [∀ e j, Fintype (B e j)]
  (U : ∀ e j, Matrix D (B e j) L) (V : ∀ e j, Matrix (B e j) D L)

private def sectorAssignments : (∀ e, Σ j,B e j) ≃ (Σ q : (∀ e,J e), ∀ e,B e (q e)) where
  toFun z := ⟨fun e => (z e).1,fun e => (z e).2⟩
  invFun z e := ⟨z.1 e,z.2 e⟩
  left_inv z := by funext e; rfl
  right_inv z := by cases z; rfl

def terminalSectorTable (q : ∀ e, J e) (v : d.W) :
    (∀ i : d.I v, B (edge d.pin v i) (q (edge d.pin v i))) → L :=
  compressActive d.pin (fun e => U e (q e)) (fun e => V e (q e)) (fun v z => θ (d.table v z)) v

def terminalSectorValue (q : ∀ e, J e) : L :=
  ∑ z : ∀ e, B e (q e), ∏ v, d.terminalSectorTable θ U V q v (fun i => z (edge d.pin v i))

omit [(e : d.C) → Fintype (J e)] [(e : d.C) → (j : J e) → Fintype (B e j)] in
private theorem terminalSector_read (q : ∀ e, J e) (v : d.W)
    (z : ∀ i : d.I v, B (edge d.pin v i) (q (edge d.pin v i))) :
    compressActive d.pin (fun e => Cut.joinRead (U e)) (fun e => Cut.joinWrite (V e))
      (fun v x => θ (d.table v x)) v (fun i => ⟨q (edge d.pin v i),z i⟩) =
    d.terminalSectorTable θ U V q v z := by
  unfold terminalSectorTable compressActive
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (· * θ (d.table v x))
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : dual d.pin v i = true
  · simp only [incidenceWrite,ite_eq_left h,Cut.joinRead,Matrix.transpose_apply]
  · simp only [incidenceWrite,ite_eq_right h,Cut.joinWrite]

/-- Recover the full scalar as a sum over the actual terminal labels. The
total terminal projector is checked against the active primal flattening. -/
theorem value_terminal_sectors (A : d.C → Matrix D D d.K) (P : ∀ e, J e → Matrix D D L)
    (padded : ∀ e, Cut.Padded (P e)) (uv : ∀ e j, U e j * V e j = P e j)
    (vu : ∀ e j, V e j * U e j = 1) (total : ∀ e, ∑ j, P e j = (A e).map θ)
    (active : ∀ v i, Images.Range (localFlatten d.table v i)
      (if dual d.pin v i then (A (edge d.pin v i))ᵀ else A (edge d.pin v i))) :
    θ d.value = ∑ q : ∀ e,J e, d.terminalSectorValue θ U V q := by
  have contracted := d.value_active_frames θ (fun e => Cut.joinRead (U e)) (fun e => Cut.joinWrite (V e)) A
    (fun e => (Cut.join_projector (P e) (U e) (V e) (uv e)).trans (total e))
    (fun e => by
      refine (Cut.join_inverse (padded e) (U e) (V e) (uv e) (vu e)).trans ?_
      ext a b
      simp only [Matrix.one_apply]
      congr 1) active
  refine contracted.trans ?_
  unfold terminalSectorValue
  refine Eq.trans ?_ (Fintype.sum_sigma (fun z : Σ q : (∀ e,J e), ∀ e,B e (q e) =>
    ∏ v, d.terminalSectorTable θ U V z.1 v (fun i => z.2 (edge d.pin v i))))
  apply Fintype.sum_equiv (sectorAssignments d (B:=B))
  intro z
  apply Finset.prod_congr rfl
  intro v _
  exact d.terminalSector_read θ U V (fun e => (z e).1) v (fun i => (z (edge d.pin v i)).2)

end Holant.Channel.Filtration.Data
