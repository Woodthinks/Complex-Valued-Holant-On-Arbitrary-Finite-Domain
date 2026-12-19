import Holant.MachineScanCoefficient
import Holant.MachineScanAlgebra

/-! The transport test is intrinsic on the active corner, including
singular projectors in the ambient edge alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical Kronecker

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y]
  {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K}
  {P T : Matrix X X K} {Q : Matrix (X × X) (X × X) K}

theorem Record.map_corner {L : Type} [Field L] (θ : K →+* L) (h : Record F G T P Q) :
    Record (F.map θ) (G.map θ) (T.map θ) (P.map θ) (Q.map θ) := by
  have oneX : (1 : Matrix X X K).map θ = 1 := Matrix.map_one θ (map_zero θ) (map_one θ)
  have oneY : (1 : Matrix Y Y K).map θ = 1 := Matrix.map_one θ (map_zero θ) (map_one θ)
  refine ⟨?_,fun i j k l => congrArg θ (h.flip i j k l),?_,?_⟩
  · have u := congrArg (fun M : Matrix X X K => M.map θ) h.inverse
    rwa [Matrix.map_mul,firstTrace_map,Matrix.map_mul] at u
  · intro i j
    obtain ⟨hP,M,hM⟩ := h.acts i j
    have hr : (readPair Q (Matrix.single i j 1)).map θ = readPair (Q.map θ) (Matrix.single i j 1) := by
      have e := read_map θ Q (Matrix.single i j 1)
      rwa [single_map] at e
    refine ⟨?_,M.map θ,?_⟩
    · have e := congrArg (fun A : Matrix X X K => A.map θ) hP
      rwa [Matrix.map_mul,hr] at e
    · have u := congrArg (fun A : Matrix (X × Y) Z K => A.map θ) hM
      simpa only [Matrix.map_mul,pair_map,oneX,oneY,hr] using u
  · intro i j
    have u := congrArg (fun A : Matrix X X K => A.map θ) (h.fixed i j)
    change (read Q _).map θ = _ at u
    rwa [read_map,sample_map,Matrix.map_mul,single_map] at u

theorem Record.left_support (h : Record F G T P Q)
    (hF : (P ⊗ₖ (1 : Matrix Y Y K)) * F = F) {D : Matrix X X K}
    (hd : Supported F P D) : P * D = D := by
  obtain ⟨hp,M,hM⟩ := hd
  let B := (1 : Matrix X X K) ⊗ₖ M
  let U := P ⊗ₖ (1 : Matrix Y Y K)
  have hc : U * B = B * U := by
    rw [show U = P ⊗ₖ (1 : Matrix Y Y K) from rfl,
      show B = (1 : Matrix X X K) ⊗ₖ M from rfl,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  have e : sample (F * G) T M = D := by
    rw [sample,← Matrix.mul_assoc,← hM,Matrix.mul_assoc,partial_action,
      Matrix.mul_assoc,h.inverse,hp]
  rw [← e]
  change P * (firstTrace (B * (F * G)) * T) = firstTrace (B * (F * G)) * T
  rw [← Matrix.mul_assoc,← partial_action,← Matrix.mul_assoc,hc,Matrix.mul_assoc,
    ← Matrix.mul_assoc U,hF]

variable {A : Type} [Fintype A] [DecidableEq A]
  (U : Matrix X A K) (V : Matrix A X K)

abbrev compressKet (F : Matrix (X × Y) Z K) : Matrix (A × Y) Z K :=
  (V ⊗ₖ (1 : Matrix Y Y K)) * F

omit [Fintype Z] in
theorem compress_supported (hP : U * V = P) {D : Matrix X X K}
    (hD : Supported F P D) : Supported (compressKet V F) 1 (V * D * U) := by
  obtain ⟨hd,E,he⟩ := hD
  refine ⟨Matrix.mul_one _,E,?_⟩
  have hleft : ((V * D * U) ⊗ₖ (1 : Matrix Y Y K)) * (V ⊗ₖ (1 : Matrix Y Y K)) =
      (V ⊗ₖ (1 : Matrix Y Y K)) * (D ⊗ₖ (1 : Matrix Y Y K)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc (V * D),hP,Matrix.mul_assoc V,hd]
  have hright : ((1 : Matrix A A K) ⊗ₖ E) * (V ⊗ₖ (1 : Matrix Y Y K)) =
      (V ⊗ₖ (1 : Matrix Y Y K)) * ((1 : Matrix X X K) ⊗ₖ E) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  unfold compressKet
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hleft,hright,Matrix.mul_assoc,
    Matrix.mul_assoc,he]

theorem lift_supported (hP : U * V = P) (hV : V * U = 1)
    (hF : (P ⊗ₖ (1 : Matrix Y Y K)) * F = F) {D : Matrix A A K}
    (hD : Supported (compressKet V F) 1 D) : Supported F P (U * D * V) := by
  refine ⟨?_,?_⟩
  · rw [← hP,Matrix.mul_assoc (U * D),← Matrix.mul_assoc V,hV,Matrix.one_mul]
  · have h := hD.2.forward (U := U) (V := V) (S := (1 : Matrix Y Y K)) (T := 1)
      hV (Matrix.one_mul _) (1 : Matrix Z Z K)
    rwa [Matrix.mul_one,compressKet,← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,hP,hF] at h

def compressProjection (Q : Matrix (X × X) (X × X) K) : Matrix (A × A) (A × A) K :=
  Matrix.of fun a b => (V * readPair Q (U * Matrix.single b.2 a.2 (1 : K) * V) * U) a.1 b.1

omit [DecidableEq X] in
theorem read_compressProjection (Q : Matrix (X × X) (X × X) K) (D : Matrix A A K) :
    readPair (compressProjection U V Q) D = V * readPair Q (U * D * V) * U := by
  induction D using Matrix.induction_on' with
  | h_zero =>
    simp [read_zero]
  | h_add M N hM hN =>
    rw [read_add,hM,hN,Matrix.mul_add,Matrix.add_mul,read_add,Matrix.mul_add,Matrix.add_mul]
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : K) = Matrix.single i j c by simp,
      read_smul,Matrix.mul_smul,Matrix.smul_mul,read_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (c • ·) (Matrix.ext fun x y => read_unit (compressProjection U V Q) j i x y)

theorem Record.compress_projection (h : Record F G T P Q)
    (hP : U * V = P) (hV : V * U = 1) (hF : (P ⊗ₖ (1 : Matrix Y Y K)) * F = F) :
    Projection (Supported (compressKet V F) 1) (compressProjection U V Q) := by
  have cancel (D : Matrix A A K) : V * (U * D * V) * U = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc V,hV,Matrix.one_mul,Matrix.mul_assoc,hV,Matrix.mul_one]
  have undo {D : Matrix X X K} (hD : Supported F P D) : U * (V * D * U) * V = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc U,hP,h.left_support hF hD,
      Matrix.mul_assoc,hP,hD.1]
  have trace_pair (D : Matrix X X K) (E : Matrix A A K) :
      trace ((V * D * U) * E) = trace (D * (U * E * V)) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc V,Matrix.trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  have fit (D : Matrix A A K) : Fits (Supported (compressKet V F) 1) D
      (V * readPair Q (U * D * V) * U) := by
    refine ⟨compress_supported U V hP (h.into _),fun E hE => ?_⟩
    rw [trace_pair, (h.fit _).2 _ (lift_supported U V hP hV hF hE),← trace_pair,cancel]
  intro D N
  rw [read_compressProjection]
  refine ⟨fun g => ?_,fun e => e.symm ▸ fit D⟩
  have hn : Supported F P (U * N * V) := lift_supported U V hP hV hF g.1
  have hs : Fits (Supported F P) (U * D * V) (U * N * V) := by
    refine ⟨hn, fun E hE => ?_⟩
    have he := g.2 _ (compress_supported U V hP hE)
    rw [Matrix.trace_mul_comm N,Matrix.trace_mul_comm D,trace_pair,trace_pair,
      Matrix.trace_mul_comm E,Matrix.trace_mul_comm E] at he
    exact he
  rw [← cancel N,(h.projected _ _).mp hs]

end Holant.Oracle.Chart.Transfer
