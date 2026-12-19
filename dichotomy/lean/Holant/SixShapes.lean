import Holant.SixTriangle

/-! A bounded list of dimensions suffices for a fixed boundary. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


theorem frame_le {I : Type} [Fintype I] [DecidableEq I] (L : Frame X I) :
    Fintype.card I ≤ Fintype.card X := by
  rw [← Matrix.rank_one (R := ℂ) (n := I),← L.isometry]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

theorem arms_le (L : Frame X (Arms a b)) (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i)) :
    n ≤ Fintype.card X ∧ (∀ i, a i ≤ Fintype.card X) ∧ (∀ i, b i ≤ Fintype.card X) := by
  have le {m : ℕ} (u : Fin m → Arms a b) (hu : Function.Injective u) :
      m ≤ Fintype.card X :=
    (Fintype.card_fin m).symm.le.trans ((Fintype.card_le_of_injective u hu).trans (frame_le L))
  refine ⟨le (fun i => arm i (e i) (f i)) (fun _ _ h => congrArg Sigma.fst h),
    fun i => le (fun x => arm i x (f i)) ?_,fun i => le (fun y => arm i (e i) y) ?_⟩
  · intro x y h
    simpa [arm] using h
  intro x y h
  simpa [arm] using h

abbrev Sizes (d : ℕ) := Σ k : Fin (d+1), (Fin k.val → Fin (d+1)) ×
    (Fin k.val → Fin (d+1)) × (Fin k.val → Fin (d+1))

abbrev Shaped (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] {d : ℕ} (s : Sizes d) :=
  Triangle X Y Z (fun i => (s.2.1 i).val) (fun i => (s.2.2.1 i).val) (fun i => (s.2.2.2 i).val)

abbrev maxAxis (X Y : Type) [Fintype X] [Fintype Y] := max (Fintype.card X) (Fintype.card Y)

theorem Triangle.size (T : Triangle X Y Z a b c) :
    ∃ (s : Sizes (maxAxis X Y)) (W : Shaped X Y Z s), T.ket = W.ket := by
  let e := fun i => Classical.choice (Blocks.inhabited_index (T.A i))
  let f := fun i => Classical.choice (Blocks.inhabited_index (T.B i))
  let g := fun i => Classical.choice (Blocks.inhabited_index (T.C i))
  obtain ⟨hn,ha,hb⟩ := arms_le T.L e f
  have hc := (arms_le T.R e g).2.2
  have hx : Fintype.card X ≤ maxAxis X Y := le_max_left _ _
  have hy : Fintype.card Y ≤ maxAxis X Y := le_max_right _ _
  exact ⟨⟨⟨n,Nat.lt_succ_of_le (hn.trans hx)⟩,
    fun i => ⟨a i,Nat.lt_succ_of_le ((ha i).trans hx)⟩,
    fun i => ⟨b i,Nat.lt_succ_of_le ((hb i).trans hx)⟩,
    fun i => ⟨c i,Nat.lt_succ_of_le ((hc i).trans hy)⟩⟩,T,rfl⟩

end Holant.Six
