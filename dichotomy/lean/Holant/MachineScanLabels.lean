import Holant.MachineScanRank
import Holant.MachineScanPlace

/-! Descent of the distinct projected supports. A fresh label is one
distinct nonzero image, with no chosen representative needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


structure Enumerates (Q : J → Matrix A A K) (S : I → Matrix A A K) : Prop where
  cut : Cut S
  every : ∀ j, Q j = 0 ∨ ∃ i, Q j = S i
  all : ∀ i, ∃ j, S i = Q j

variable {v : Place K} {X : Matrix A B ℂ} {M : Matrix A A ℂ}

omit [Fintype A] [Fintype B] in
theorem same_value {L : Matrix A B K} {L' : Matrix A B K}
    (h : Along v X L) (h' : Along v X L') : L = L' := by
  obtain ⟨U,g,rfl⟩ := h
  obtain ⟨V,q,rfl⟩ := h'
  rw [Images.same v.A.subtype Subtype.val_injective (g.trans q.symm)]

theorem range_exists [DecidableEq A] {L : Matrix A B K} {L' : Matrix B A K}
    (h : Along v X L) (h' : Along v Xᴴ L')
    (r : Replay.regular (Filtration.ReplayOp.Good v) (X * Xᴴ))
    (p : SupportOf (X * Xᴴ) M) : ∃ N, Along v M N ∧ Range L N := by
  obtain ⟨U,g,rfl⟩ := h
  obtain ⟨V,q,_⟩ := h'
  have a : v.A.subtype.mapMatrix (U * V) = X * Xᴴ := by
    change (U * V).map v.A.subtype = _
    rw [Matrix.map_mul,g,q]
  let W : Filtration.ReplayOp.View K A := ⟨1,fun _ => 0⟩
  have b : Filtration.ReplayOp.At v W (X * Xᴴ) :=
    ⟨_,a,Filtration.ReplayOp.stable.mpr (fun _ _ _ => le_rfl)⟩
  obtain ⟨T,t,_⟩ := b.support (Matrix.posSemidef_self_mul_conjTranspose _) r p
  rw [← t] at p
  exact ⟨_,⟨T,t,rfl⟩,Range.specialize (c := 1) (by rwa [one_smul]) a r p⟩

variable {D : I → Channel.Op A} {N : J → Channel.Op A}

theorem sectors [Fintype I] {p : ℕ} [CharP K p] (hp : Fintype.card A < p)
    (h : Sectors D)
    (a : ∀ j, N j = 0 ∨ ∃ i, N j = D i)
    (b : ∀ i, ∃ j, D i = N j)
    (r : ∀ j, Along v (N j) (Q j))
    (z : Along v (∑ i, D i) P) (f : ∀ j, Range (F j) (Q j)) :
    Scan F P Q ∧ ∃ S : I → Matrix A A K, (∀ i, Along v (D i) (S i)) ∧ Enumerates Q S := by
  have ex (i : I) : ∃ U, Along v (D i) U := by
    obtain ⟨j,hj⟩ := b i
    exact ⟨Q j,hj.symm ▸ r j⟩
  choose U hu using ex
  have cut : Cut U := by
    unfold Along at hu
    choose L x y using hu
    rw [← show (fun i => (L i).map v.reduce) = U from funext y]
    rw [← show (fun i => (L i).map v.A.subtype) = D from funext x] at h
    exact reduce_cut (E := L) v.A.subtype v.reduce Subtype.val_injective hp h
  have all (i : I) : ∃ j, U i = Q j := by
    obtain ⟨j,hj⟩ := b i
    exact ⟨j,same_value (hu i) (hj.symm ▸ r j)⟩
  have every (j : J) : Q j = 0 ∨ ∃ i, Q j = U i := by
    rcases a j with l|⟨i,g⟩
    · exact .inl (same_value (l ▸ r j : Along v 0 (Q j))
        ⟨0,Matrix.map_zero _ (map_zero _),Matrix.map_zero _ (map_zero _)⟩)
    exact .inr ⟨i,same_value (r j) (g.symm ▸ hu i)⟩
  refine ⟨?_,U,hu,cut,every,all⟩
  rw [same_value z (Along.sum hu)]
  exact Scan.of_cut rfl cut f every all

end Holant.Oracle.Chart.Images
