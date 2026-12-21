import Framework.TwoPeaks
import Framework.LeastRank

/-! Minimal real rank and the projective orthogonal action. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℝ)} {X : Matrix D R ℝ}
variable {A W : Matrix D D ℝ} {C : Matrix R R ℝ}

structure Terminal (S : Submonoid (Matrix D D ℝ)) (X : Matrix D R ℝ) : Prop where
  orth : Xᵀ*X=1
  mem : X*Xᵀ ∈ S
  least : ∀ W ∈ S, W ≠ 0 → Fintype.card R ≤ W.rank

theorem terminal [Nonempty D] (h : Closed S) :
    ∃ r : ℕ, 0<r ∧ ∃ X : Matrix D (Fin r) ℝ, Terminal S X := by
  classical
  have all : ∃ r : ℕ, ∃ A ∈ S, A ≠ 0 ∧ A.rank=r := ⟨_,1,S.one_mem,one_ne_zero,rfl⟩
  obtain ⟨A,m,ne,e⟩ := Nat.find_spec all
  obtain ⟨P,p,_,_,n,hp,_,r,X,x,q⟩ := gram_peak h m ne
  have rnk : P.rank=r := by simpa only [q,Fintype.card_fin] using frame_rank x
  refine ⟨r,?_,X,x,by rw [q];exact p,fun W w z => ?_⟩
  · rw [← rnk]
    exact Nat.pos_of_ne_zero (fun g => n ((Rank.zero_iff _).mp g))
  · rw [Fintype.card_fin,← rnk]
    exact hp.trans (e.le.trans (Nat.find_min' all ⟨W,w,z,rfl⟩))

namespace Terminal

def corner (f : Terminal S X) : Submonoid (Matrix R R ℝ) where
  carrier := {C | X*C*Xᵀ ∈ S}
  one_mem' := by rw [Set.mem_ofPred_eq,Matrix.mul_one]; exact f.mem
  mul_mem' {A B} a b := by
    have e := S.mul_mem a b
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (X*A),f.orth,
      Matrix.mul_one,Matrix.mul_assoc X A B] at e
    exact e

theorem closed (f : Terminal S X) (h : Closed S) : Closed f.corner where
  scale C c a := by
    change X*(a • C)*Xᵀ ∈ S
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact h.scale _ c _
  tr C c := by
    change X*Cᵀ*Xᵀ ∈ S
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using
      (show (X*C*Xᵀ)ᵀ ∈ S from h.tr _ c)
  closed := h.closed.preimage
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const :
      Continuous fun M : Matrix R R ℝ => X*M*Xᵀ)

theorem read (f : Terminal S X) (w : W ∈ S) : Xᵀ*W*X ∈ f.corner := by
  change X*(Xᵀ*W*X)*Xᵀ ∈ S
  simpa only [Matrix.mul_assoc] using S.mul_mem (S.mul_mem f.mem w) f.mem

theorem full (f : Terminal S X) (c : C ∈ f.corner) (ne : C ≠ 0) : IsUnit C := by
  have h : X*C*Xᵀ ≠ 0 := by
    intro e
    have d := congrArg (fun B => Xᵀ * B * X) e
    rw [← Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc Xᵀ,f.orth,one_mul,
      Matrix.mul_assoc,f.orth,mul_one,Matrix.mul_zero,Matrix.zero_mul] at d
    exact ne d
  exact Rows.full_rank ((f.least _ c h).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

variable [Nonempty R]

theorem conformal (f : Terminal S X) (h : Closed S)
    (c : C ∈ f.corner) (ne : C ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ Cᵀ*C=a • (1 : Matrix R R ℝ) := by
  obtain ⟨P,p,a,pos,n,_,e,_,Z,z,q⟩ := gram_peak (f.closed h) c ne
  have idem : P*P=P := by
    rw [← q,← Matrix.mul_assoc,Matrix.mul_assoc Z Zᵀ Z,z,Matrix.mul_one]
  have one : P=1 := (f.full p n).mul_left_inj.mp (by rw [idem,one_mul])
  rw [one,mul_one] at e
  exact ⟨a,pos,e⟩

theorem trace_formula (f : Terminal S X) (h : Closed S) (w : W ∈ S) :
    let C := Xᵀ*W*X
    Cᵀ*C=(trace (Cᵀ*C) / Fintype.card R) • (1 : Matrix R R ℝ) := by
  dsimp only
  by_cases ne : Xᵀ*W*X=0
  · simp [ne]
  obtain ⟨a,_,e⟩ := f.conformal h (f.read w) ne
  have r : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [e,trace_smul,trace_one,smul_eq_mul,mul_div_cancel_right₀ _ r]

end Terminal

theorem rank_exit [Nonempty D] {T : Submonoid (Matrix D D ℂ)}
    (sat : Rows.Saturated T) (tr : ∀ W ∈ T, Wᵀ ∈ T) (f : Terminal (points T) X)
    (m : A ∈ points T) (u : IsUnit A) (diff : ¬ ∃ c : ℝ, Aᵀ*A=c • (1 : Matrix D D ℝ)) :
    2*Fintype.card R ≤ Fintype.card D := by
  have h := closed_points sat tr
  have a := inverse sat ((points T).mul_mem (h.tr _ m) m)
    (IsUnit.mul (by rw [isUnit_iff_isUnit_det,det_transpose]; exact
      (isUnit_iff_isUnit_det _).mp u) u)
  obtain ⟨P,p,n,k⟩ := two_peaks h m u a diff
  exact (Nat.mul_le_mul_left _ (f.least P p n)).trans k

end Holant.Framework.Euclidean
