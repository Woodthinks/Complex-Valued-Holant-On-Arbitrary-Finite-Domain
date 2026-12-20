import Holant.MachineFibrePureTrace
import Holant.ChannelFlagCoordinate

/-! Realize the padded arcs by inclusions of their actual spin alphabets.
All route comparisons are then pointwise equations on genuine letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Tour.Pairing
open Matrix Channel.Filtration.Controlled
open scoped Classical

variable {m d n : ℕ} {A K Ω : Type} [Field K] [Field Ω]

def spinEmbedding (bound : n ≤ d) (number : A ≃ Fin n) : A ↪ Fin d :=
  number.toEmbedding.trans (Fin.castLEEmb bound)

theorem spinEmbedding_range (bound : n ≤ d) (number : A ≃ Fin n) (i : Fin d) :
    i ∈ Set.range (spinEmbedding bound number) ↔ i.val < n := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (number a).isLt
  · intro h
    refine ⟨number.symm ⟨i.val,h⟩,Fin.ext ?_⟩
    change (number (number.symm ⟨i.val,h⟩)).val = i.val
    rw [number.apply_symm_apply]

variable (P : Pairing m) (w : Fin m → ℕ) (small : ∀ i,w i ≤ d)
  (arc : End m → ℕ → ℕ → K) (φ : K →+* Ω)
  (letters : End m → Type) [∀ s,Fintype (letters s)]
  (number : ∀ s,letters s ≃ Fin (w s.1))

/-- The comparison uses the native values only within the two indicated
letter sets. Added rows and columns are zero by construction. -/
theorem pad_entries (s : End m)
    (M : Matrix (letters s) (letters (P.advance s)) Ω) (c : Ω)
    (entry : ∀ a b,φ (arc s (number s a).val (number (P.advance s) b).val) = c * M a b) :
    (P.pad w arc d s).map φ = c •
      (inc Ω (spinEmbedding (small s.1) (number s)) * M *
        (inc Ω (spinEmbedding (small (P.advance s).1) (number (P.advance s))))ᵀ) := by
  let l := spinEmbedding (small s.1) (number s)
  let r := spinEmbedding (small (P.advance s).1) (number (P.advance s))
  ext i j
  change φ (if i.val < w s.1 ∧ j.val < w (P.advance s).1 then arc s i.val j.val else 0) =
    c * (inc Ω l * M * (inc Ω r)ᵀ) i j
  by_cases hi : i.val < w s.1
  · obtain ⟨a,rfl⟩ := (spinEmbedding_range (small s.1) (number s) i).mpr hi
    by_cases hj : j.val < w (P.advance s).1
    · obtain ⟨b,rfl⟩ := (spinEmbedding_range (small (P.advance s).1)
        (number (P.advance s)) j).mpr hj
      rw [ite_eq_left ⟨hi,hj⟩,Matrix.mul_assoc,inc_at]
      have right : (M * (inc Ω r)ᵀ) a (r b) = M a b := by
        simp [Matrix.mul_apply,inc]
      rw [right]
      exact entry a b
    · have absent (b : letters (P.advance s)) : j ≠ r b :=
        fun eq => hj ((spinEmbedding_range _ _ _).mp ⟨b,eq.symm⟩)
      rw [ite_eq_right (fun h => hj h.2),map_zero,Matrix.mul_assoc,inc_at]
      simp [Matrix.mul_apply,inc,absent]
  · have absent : i ∉ Set.range l := mt (spinEmbedding_range _ _ _).mp hi
    rw [ite_eq_right (fun h => hi h.1),map_zero,Matrix.mul_assoc,inc_out l _ i absent,mul_zero]

end Holant.Oracle.Tour.Pairing

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Channel.Filtration.Controlled
open scoped Classical

variable {X I K L Ω D : Type} [Field K] [Field L] [Field Ω] [Fintype D]
  {m n t r d : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  (A : ActualVisits T G x) (P : Pairing m) (e : Fin m ↪o Fin n)
  (num : Fin r ≃ D × D) (j : L →+* Ω)
  (w : Fin m → ℕ) (small : ∀ i,w i ≤ d)
  (arc : End m → ℕ → ℕ → K) (φ : K →+* Ω)
  (letters : End m → Type) [∀ s,Fintype (letters s)]
  (number : ∀ s,letters s ≃ Fin (w s.1))
  (lift : ∀ s,SlotLift (A.slotProjector e num j s) (letters s))

def PureSlots.ofCoefficients
    (law : ∀ s,(lift s).TraceLaw)
    (steps : ∀ s,
      ∃ (M : Matrix (letters s) (letters (P.advance s)) Ω)
        (N : Matrix (letters (P.advance s)) (letters s) Ω),
        M * N = 1 ∧ N * M = 1 ∧
        A.slotTransfer e num j s (P.advance s) =
          C ((lift s).bridge (lift (P.advance s)) M N) ((lift (P.advance s)).bridge (lift s) N M) ∧
        ∃ c : Ω,c ≠ 0 ∧ ∀ a b,φ (arc s (number s a).val (number (P.advance s) b).val) = c * M a b) :
    A.PureSlots P e num j (fun s => (P.pad w arc d s).map φ) where
  letters := letters
  lift := lift
  trace := law
  embed s := inc Ω (Pairing.spinEmbedding (small s.1) (number s))
  read s := (inc Ω (Pairing.spinEmbedding (small s.1) (number s)))ᵀ
  retract s := inc_left _
  step s u eq := by
    subst u
    obtain ⟨M,N,mn,nm,visit,c,hc,entry⟩ := steps s
    exact ⟨M,N,mn,nm,visit,c,hc,P.pad_entries w small arc φ letters number s M c entry⟩

end Holant.Oracle.Transfer.ActualVisits
