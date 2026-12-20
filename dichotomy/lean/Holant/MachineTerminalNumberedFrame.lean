import Holant.MachineTerminalShapePadding
import Holant.MachineMultiSlotSupported

/-! Simultaneous sector coordinates from the numbered geometric slot
algebras, with every missing number represented by the zero projector. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {I D K : Type} [Fintype I] [Fintype D] [DecidableEq D]
  [Nonempty D] [Field K] [IsAlgClosed K] {p d : ℕ} [CharP K p]

def numberedProjector (number : I ↪ Fin d)
    (Q : I → Matrix (D × D) (D × D) K) (i : Fin d) :
    Matrix (D × D) (D × D) K :=
  if h : ∃ k,number k = i then Q h.choose else 0

omit [Fintype D] [DecidableEq D] [Nonempty D] [IsAlgClosed K] in
theorem numberedProjector_at (number : I ↪ Fin d)
    (Q : I → Matrix (D × D) (D × D) K) (i : I) :
    numberedProjector number Q (number i) = Q i := by
  have h : ∃ k,number k = number i := ⟨i,rfl⟩
  have equal : h.choose = i := number.injective h.choose_spec
  simp only [numberedProjector,dite_eq_left h,equal]

omit [Fintype D] [DecidableEq D] [Nonempty D] [IsAlgClosed K] in
theorem numberedProjector_absent (number : I ↪ Fin d)
    (Q : I → Matrix (D × D) (D × D) K) (i : Fin d)
    (missing : ∀ k,number k ≠ i) : numberedProjector number Q i = 0 := by
  simp [numberedProjector,missing]

theorem supported_of_numbered
    (number : I ↪ Fin d) (size : I → Fin (d + 1)) (positive : ∀ i,0 < (size i).val)
    (P : Matrix D D K) (Q : I → Matrix (D × D) (D × D) K)
    (idem : P * P = P) (live : P ≠ 0) (large : Fintype.card D ^ 2 < p)
    (full : Fintype.card (ShapeWord (paddedShape number size)) = P.rank)
    (corner : ∀ i,CornerProjection (Q i) P)
    (casimir : ∀ i,CasimirIdentity (Q i) P
      (Fintype.card (Rest (ShapeLetter (paddedShape number size)) (number i))))
    (rank : ∀ i,(Q i).rank = (size i).val ^ 2)
    (independent : ∀ i j,i ≠ j → ∀ a b c e,
      Commute (projectionEntry (Q i) a b) (projectionEntry (Q j) c e)) :
    Supported d K P (numberedProjector number Q) (paddedShape number size) := by
  let s := paddedShape number size
  let R := numberedProjector number Q
  have present (i : Fin d) (active : (s i).val ≠ 0) : ∃ k,number k = i := by
    by_contra h
    have missing : ∀ k,number k ≠ i := by simpa using h
    have z := paddedShape_absent number size i missing
    exact active (congrArg Fin.val z)
  have active (i : I) : (s (number i)).val ≠ 0 := by
    rw [show s (number i) = size i from paddedShape_at number size i]
    exact (positive i).ne'
  apply supported_of_sector_projectors P R s idem live large full
  · intro i hi
    obtain ⟨k,rfl⟩ := present i hi
    simpa only [R,numberedProjector_at] using corner k
  · intro i hi
    obtain ⟨k,rfl⟩ := present i hi
    simpa only [R,numberedProjector_at] using casimir k
  · intro i hi
    obtain ⟨k,rfl⟩ := present i hi
    simpa only [R,numberedProjector_at,s,paddedShape_at] using rank k
  · intro i hi
    have missing : ∀ k,number k ≠ i := by
      intro k eq
      subst i
      exact active k hi
    exact numberedProjector_absent number Q i missing
  · intro i j ne a b c e
    by_cases hi : ∃ k,number k = i
    · obtain ⟨k,rfl⟩ := hi
      by_cases hj : ∃ l,number l = j
      · obtain ⟨l,rfl⟩ := hj
        rw [show R (number k) = Q k from numberedProjector_at number Q k,
          show R (number l) = Q l from numberedProjector_at number Q l]
        exact independent k l (fun h => ne (congrArg number h)) a b c e
      · have missing : ∀ l,number l ≠ j := by simpa using hj
        rw [show R j = 0 from numberedProjector_absent number Q j missing]
        exact Commute.zero_right _
    · have missing : ∀ k,number k ≠ i := by simpa using hi
      rw [show R i = 0 from numberedProjector_absent number Q i missing]
      exact Commute.zero_left _

end Holant.Oracle.Chart.JointFrame
