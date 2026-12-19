import Holant.MachineTerminalPaired
import Holant.MachineFrame
import Holant.ResidueTransportLift

/-! Recover rectangular frames for the matrix-space projections read
from terminal pages. The frame search uses the same arithmetic field,
with the rank recovered as a finite label. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Chart
open Matrix

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Field K]

omit [DecidableEq A] in
theorem rank_of_paired_frame {P : Matrix A A K} {U : Matrix A B K} {V : Matrix B A K}
    (uv : U * V = P) (vu : V * U = 1) : P.rank = Fintype.card B := by
  apply le_antisymm
  · rw [← uv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  have h : V * P * U = 1 := by
    rw [← uv,← Matrix.mul_assoc,vu,Matrix.one_mul,vu]
  have hle : (V * P * U).rank ≤ P.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rwa [h,Matrix.rank_one] at hle

omit [DecidableEq A] in
theorem paired_frame_opposite {P : Matrix A A K} {U : Matrix A B K} {V : Matrix B A K}
    (uv : U * V = P) (vu : V * U = 1) : Vᵀ * Uᵀ = Pᵀ ∧ Uᵀ * Vᵀ = 1 := by
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,uv,vu,Matrix.transpose_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq A] in
theorem paired_frame_compare {C : Type} [Fintype C] [DecidableEq C]
    {P : Matrix A A K} {U : Matrix A B K} {V : Matrix B A K}
    {W : Matrix A C K} {Z : Matrix C A K}
    (uv : U * V = P) (vu : V * U = 1) (wz : W * Z = P) (zw : Z * W = 1) :
    (V * W) * (Z * U) = 1 ∧ (Z * U) * (V * W) = 1 ∧
      U * (V * W) = W ∧ (Z * U) * V = Z := by
  have hU : P * U = U := by rw [← uv,Matrix.mul_assoc,vu,Matrix.mul_one]
  have hW : P * W = W := by rw [← wz,Matrix.mul_assoc,zw,Matrix.mul_one]
  have hZ : Z * P = Z := by rw [← wz,← Matrix.mul_assoc,zw,Matrix.one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc V W Z,wz,Matrix.mul_assoc,hU,vu]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc Z U V,uv,Matrix.mul_assoc,hW,zw]
  · rw [← Matrix.mul_assoc,uv,hW]
  · rw [Matrix.mul_assoc,uv,hZ]

theorem idempotent_frame_unit (P : Matrix A A K) (h : P * P = P) :
    ∃ (U : Matrix A (Fin P.rank × Unit) K) (V : Matrix (Fin P.rank × Unit) A K),
      U * V = P ∧ V * U = 1 := by
  obtain ⟨U,V,uv,vu⟩ := idempotent_frame P h
  let r : (Fin P.rank × Unit) ≃ Fin P.rank :=
    ⟨Prod.fst,fun a => (a,()),fun ⟨_,_⟩ => rfl,fun _ => rfl⟩
  refine ⟨U.submatrix id r,V.submatrix r id,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,uv,Matrix.submatrix_id_id]
  · change V.submatrix r (Equiv.refl A) * U.submatrix (Equiv.refl A) r = 1
    rw [Matrix.submatrix_mul_equiv,vu,Matrix.submatrix_one_equiv]

section Read
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L} [∀ x, Field (L x)]
  (g : e.RingOps false (fun _ => True) enc)
  {P : ∀ x, Matrix A A (L x)}

include g
theorem idempotent_frame_read (hp : MatRead enc e P) (square : ∀ x, P x * P x = P x) :
    ∃ (size : X → Fin (Fintype.card A + 1))
      (U : ∀ x, Matrix A (Fin (size x).val × Unit) (L x))
      (V : ∀ x, Matrix (Fin (size x).val × Unit) A (L x)),
      Tests enc size ∧
      (∀ j, MatRead (fun x : {x // size x = j} => enc x.val) (e.pull Subtype.val)
        (fun x => (U x.val).submatrix id (Equiv.cast (congrArg (fun j => Fin j.val × Unit) x.property.symm)))) ∧
      (∀ j, MatRead (fun x : {x // size x = j} => enc x.val) (e.pull Subtype.val)
        (fun x => (V x.val).submatrix (Equiv.cast (congrArg (fun j => Fin j.val × Unit) x.property.symm)) id)) ∧
      ∀ x, (size x).val = (P x).rank ∧ U x * V x = P x ∧ V x * U x = 1 := by
  classical
  let S (j : Fin (Fintype.card A + 1)) := Frame.equations (Fin j.val) Unit A Empty
  let data (x : X) := Frame.data (P x) (fun t : Empty => isEmptyElim t)
  have hd : Read enc e data := by
    rintro ⟨_ | t,i,j⟩
    · exact hp i j
    · exact isEmptyElim t
  have live (x : X) : ∃ j z, (S j).Holds (data x) z := by
    let j : Fin (Fintype.card A + 1) := ⟨(P x).rank,Nat.lt_succ_of_le (Matrix.rank_le_card_width _)⟩
    obtain ⟨U,V,hu,hv⟩ := idempotent_frame_unit (P x) (square x)
    have F : Frame (P x) (fun t : Empty => isEmptyElim t) U V (fun t : Empty => isEmptyElim t) :=
      ⟨hu,hv,fun t => isEmptyElim t⟩
    exact ⟨j,_,Frame.witness F⟩
  obtain ⟨size,readSize,ok⟩ := Known.witness (fun x j => ∃ z, (S j).Holds (data x) z)
    (fun j => (S j).feasible g hd) live
  let isSize (j : Fin (Fintype.card A + 1)) := {x // size x = j}
  have each (j : Fin (Fintype.card A + 1)) :
      ∃ (U : ∀ x : isSize j, Matrix A (Fin j.val × Unit) (L x.val))
        (V : ∀ x : isSize j, Matrix (Fin j.val × Unit) A (L x.val)),
        MatRead (fun x : isSize j => enc x.val) (e.pull Subtype.val) U ∧
        MatRead (fun x : isSize j => enc x.val) (e.pull Subtype.val) V ∧
        ∀ x, U x * V x = P x.val ∧ V x * U x = 1 := by
    let r : isSize j → X := Subtype.val
    have org : Computes (enc ∘ r) (fun y => enc (r y)) := .identity _
    obtain ⟨z,readZ,hz⟩ := (S j).select (g.read r org) (hd.read r org)
      (fun x => x.property ▸ ok x.val)
    refine ⟨fun x => Frame.left (z x),fun x => Frame.right (z x),fun i k => readZ (.inl (i,k)),
      fun i k => readZ (.inr (.inl (i,k))),fun x => ?_⟩
    have h := Frame.realizes.mp (hz x)
    exact ⟨h.project,h.inverse⟩
  choose U V hU hV hp using each
  refine ⟨size,fun x => U (size x) ⟨x,rfl⟩,fun x => V (size x) ⟨x,rfl⟩,readSize,?_,?_,?_⟩
  · intro j i k
    refine (hU j i k).cong ?_
    rintro ⟨x,hx⟩
    subst j
    rfl
  · intro j i k
    refine (hV j i k).cong ?_
    rintro ⟨x,hx⟩
    subst j
    rfl
  · intro x
    obtain ⟨uv,vu⟩ := hp (size x) ⟨x,rfl⟩
    refine ⟨?_,uv,vu⟩
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one] using
      (rank_of_paired_frame uv vu).symm

end Read
end Holant.Oracle.Chart

namespace Holant.Oracle.Chart.Transfer.BasisMap.Holds
open Matrix Channel Descent

variable {X Y K Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Field K] [Field Ω] {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap X Y Ω}
  {M : Channel.Op X} {N : Matrix Y Y K}

theorem idempotent (h : a.Holds π ρ M N) (source : M * M = M) : N * N = N :=
  (source ▸ h.mul h).unique h

end Holant.Oracle.Chart.Transfer.BasisMap.Holds
