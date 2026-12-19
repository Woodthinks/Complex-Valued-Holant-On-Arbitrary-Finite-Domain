import Holant.MachineScanCoefficient
import Holant.MachineScanAlgebra

/-! Trace projections of the linear transport equations commute with
arbitrary field extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix Transfer
open scoped Classical

variable {A B C k L : Type} [Field k] [Field L] [Algebra k L]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {F : Matrix (A × B) C k} {P : Matrix A A k}
  {Q : Matrix (A × A) (A × A) k}

theorem Projection.base_change (h : Projection (Supported F P) Q) :
    Projection (Supported (F.map (algebraMap k L)) (P.map (algebraMap k L)))
      (Q.map (algebraMap k L)) := by
  let φ := algebraMap k L
  let W := Q.map φ
  let T := Supported (F.map φ) (P.map φ)
  have fit (D : Matrix A A L) : Fits T D (readPair W D) := by
    induction D using Matrix.induction_on' with
    | h_zero =>
      rw [read_zero]
      exact ⟨supported_zero,fun _ _ => rfl⟩
    | h_add D E hD hE =>
      rw [read_add]
      exact ⟨supported_add hD.1 hE.1,fun H hH => by
        rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,hD.2 _ hH,hE.2 _ hH]⟩
    | h_std_basis i j c =>
      have hw := ((h (Matrix.single i j 1) _).mpr rfl).up (L := L)
      change Fits T ((Matrix.single i j (1 : k)).map φ)
        ((read Q (Matrix.single i j (1 : k))).map φ) at hw
      rw [read_map,single_map] at hw
      rw [← show c • Matrix.single i j (1 : L) = Matrix.single i j c by simp, read_smul]
      exact ⟨supported_smul hw.1 c,fun H hH => by
        rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,hw.2 _ hH]⟩
  intro D N
  refine ⟨fun g => ?_,fun e => e.symm ▸ fit D⟩
  have hz : T (N - readPair W D) := by
    rw [sub_eq_add_neg,← neg_one_smul L]
    exact supported_add g.1 (supported_smul (fit D).1 (-1))
  have htrace (E : Matrix A A L) (hE : T E) : (trace ((N - readPair W D) * E)) = 0 := by
    rw [Matrix.sub_mul,trace_sub,g.2 _ hE,(fit D).2 _ hE,sub_self]
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have hcoord : (N - readPair W D) i j ≠ 0 := sub_ne_zero.mpr hj
  obtain ⟨v,hv⟩ := Module.Projective.exists_dual_ne_zero k hcoord
  let M := (N - readPair W D).map v
  have hm : Fits (Supported F P) 0 M := by
    refine ⟨hz.down v,fun E hE => ?_⟩
    have he := congrArg v (htrace (E.map φ) hE.up)
    rw [traced,Supported.pull_right,map_zero] at he
    simpa only [zero_mul,trace_zero] using he
  have he := (h _ _).mp hm
  rw [read_zero] at he
  exact hv (congrArg (fun M : Matrix A A k => M i j) he)

theorem Projection.center_map {E : Type} [Field E] [Algebra k E]
    (h : Projection (Supported F 1) Q)
    (z : transportAlgebra F) (hz : ∀ a, Commute z a) :
    ∀ a : transportAlgebra (F.map (algebraMap k E)), Commute (z.val.map (algebraMap k E)) a.val := by
  intro a
  let θ := algebraMap k E
  have hP := h.base_change (L := E)
  rw [Matrix.map_one θ (map_zero θ) (map_one θ)] at hP
  have hf := (hP a.val a.val).mp ⟨a.property,fun _ _ => rfl⟩
  rw [hf]
  induction a.val using Matrix.induction_on' with
  | h_zero =>
    rw [read_zero]
    exact Commute.zero_right _
  | h_add _ _ hA hB =>
    rw [read_add]
    exact hA.add_right hB
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : E) = Matrix.single i j c by simp,read_smul]
    apply Commute.smul_right
    have hi := ((h (Matrix.single i j 1) _).mpr rfl).1
    have he : Commute z.val (readPair Q (Matrix.single i j 1)) :=
      congrArg Subtype.val (hz ⟨_,hi⟩).eq
    have hm := he.map θ.mapMatrix
    change Commute (z.val.map θ) ((read Q (Matrix.single i j 1)).map θ) at hm
    rwa [read_map,single_map] at hm

theorem Projection.center_map_hom {E : Type} [Field E]
    (θ : k →+* E) (h : Projection (Supported F 1) Q)
    (z : transportAlgebra F) (hz : ∀ a, Commute z a) :
    ∀ a : transportAlgebra (F.map θ), Commute (z.val.map θ) a.val := by
  let _ : Algebra k E := θ.toAlgebra
  exact h.center_map z hz

end Holant.Oracle.Chart
