import Holant.MachineWeylPermutation

/-!
# A line in dual frames

A Pauli line is stored with a dual operator at the opposite endpoint.
The two identities defining this presentation descend entry by entry,
using no conjugation on the residue field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix
variable {D R S : Type} [Fintype D] [DecidableEq D]

structure Pair [CommRing R] (Q : Matrix (D × D) (D × D) R)
    (M N : Matrix D D R) (c : R) : Prop where
  inverse : Mᵀ * N = 1
  rep : Q = c • vecMulVec (flat M) (flat N)

variable {Q : Matrix (D × D) (D × D) R} {M N U V : Matrix D D R} {c : R}

theorem Pair.map [CommRing R] [CommRing S] (h : Pair Q M N c) (f : R →+* S) :
    Pair (Q.map f) (M.map f) (N.map f) (f c) := by
  constructor
  · have a := congrArg (fun T : Matrix D D R => T.map f) h.inverse
    simpa [Matrix.map_mul,Matrix.transpose_map] using a
  · rw [h.rep]
    ext
    simp [Matrix.vecMulVec_apply,flat]

theorem Pair.specialize {k : Type} [CommRing R] [Field k] [CommRing S] (u : R →+* k)
    (hu : Function.Injective u) (ρ : R →+* S)
    (h : Pair (Q.map u) (M.map u) (N.map u) (u c)) :
    Pair (Q.map ρ) (M.map ρ) (N.map ρ) (ρ c) := by
  apply Pair.map _ ρ
  constructor
  · ext i j
    apply hu
    have s := congrArg (fun T : Matrix D D k => T i j) h.inverse
    simpa [Matrix.mul_apply,Matrix.one_apply,apply_ite u] using s
  · ext x y
    apply hu
    simpa [Matrix.vecMulVec_apply,flat] using congrArg (fun T : Matrix (D × D) (D × D) k => T x y) h.rep

variable [Field R]

theorem Pair.gauge (h : Pair Q M N c) (uv : U * V = 1) (vu : V * U = 1) :
    Pair (Stack.action U V * Q * Stack.action V U) (U * M * V) (Vᵀ * N * Uᵀ) c := by
  constructor
  · have v : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]
    simp only [Matrix.transpose_mul,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Vᵀ * _) Uᵀ Vᵀ,v,Matrix.mul_one,Matrix.mul_assoc Vᵀ Mᵀ,
      h.inverse,Matrix.mul_one,← Matrix.transpose_mul,uv,Matrix.transpose_one]
  · have w : (Stack.action V U)ᵀ = Stack.action Vᵀ Uᵀ := by
      ext ⟨i,j⟩ ⟨a,b⟩
      rfl
    rw [h.rep,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,w,flat_move,flat_move]

theorem Pair.image (h : Pair Q M N c) {T : Matrix D D R} (fixed : Q *ᵥ flat T = flat T) :
    ∃ a : R, T = a • M := by
  rw [h.rep,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec] at fixed
  refine ⟨c * (flat N ⬝ᵥ flat T),?_⟩
  ext i j
  have e := congrFun fixed.symm (i,j)
  change T i j = c * (M i j * _) at e
  rw [e,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_comm (M i j)]
  rfl

theorem Pair.refines {I J : Type} {A H : J → Matrix D D R}
    {P : J → Matrix (D × D) (D × D) R} {W : I → Matrix (D × D) (D × D) R}
    (pairs : ∀ j, Pair (P j) (A j) (H j) c) (used : ∀ i, W i = 0 ∨ ∃ j, W i = P j) :
    Refines W A := by
  intro i T h nz
  rcases used i with e|⟨j,e⟩
  · rw [e,Matrix.zero_mulVec] at h
    exact (nz (Matrix.ext fun i j => congrFun h.symm (i,j))).elim
  · exact ⟨j,(pairs j).image (e ▸ h)⟩

end Holant.Oracle.Chart.Weyl
