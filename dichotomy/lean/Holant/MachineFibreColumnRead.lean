import Holant.MachineFibreDigitColumn

/-! Tabulated packet columns commute with transposition and with any renumbering of the two alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Matrix Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {D U V E : Type} {s : Data D} {a : ℕ}

namespace HeadPacketReads

variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {w : ℕ}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {L : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e L w) (x : X) (i : Fin (vertexCount (d:=S x)))


variable (c : P.Coefficients) (j : Fin ((L x).pureArity i))

def ColumnRead (b : Bool) (M : Matrix U V (K x)) (l : U → ℕ) (r : V → ℕ) : Prop :=
  ∃ d : U → V → FormalEnd (S x) a → ℕ,
    MovingDigits d ((L x).pairEnd i j b) ((L x).pairEnd i j (!b)) l r ∧
    ∀ u v,∃ k : (P.fibre x).Key i,c x i k = M u v ∧ P.KeyDigits x i k (d u v)

variable {P x i c j} {b : Bool} {M : Matrix U V (K x)} {l : U → ℕ} {r : V → ℕ}

omit [Fintype D] in
theorem ColumnRead.flip (read : P.ColumnRead x i c j b M l r) :
    P.ColumnRead x i c j (!b) Mᵀ r l := by
  obtain ⟨d,motion,values⟩ := read
  refine ⟨fun v u => d u v,?_,fun v u => values u v⟩
  rw [Bool.not_not]
  exact motion.flip

omit [Fintype D] in
theorem ColumnRead.reindex (read : P.ColumnRead x i c j b M l r) {U' V' : Type}
    (g : U' ≃ U) (h : V' ≃ V) (l' : U' → ℕ) (r' : V' → ℕ)
    (hl : ∀ u,l (g u) = l' u) (hr : ∀ v,r (h v) = r' v) :
    P.ColumnRead x i c j b (M.submatrix g h) l' r' := by
  obtain ⟨d,motion,values⟩ := read
  exact ⟨fun u v => d (g u) (h v),
    ⟨fun u v => (motion.first (g u) (h v)).trans (hl u),
     fun u v => (motion.last (g u) (h v)).trans (hr v),
     fun k p q u v u' v' => motion.fixed k p q (g u) (h v) (g u') (h v')⟩,
    fun u v => values (g u) (h v)⟩

omit [Fintype D] in
theorem ColumnRead.projective {Ω : Type} [Field Ω] [Algebra (K x) Ω]
    (tile : Fibre.TerminalComparison (P.filled c x) Ω i)
    (g : U → (P.fibre x).A i j) (h : V → (P.fibre x).H i j)
    (read : P.ColumnRead x i c j false M (fun u => (g u).val) (fun v => (h v).val))
    (live : M ≠ 0) :
    ∃ z : Ω,z ≠ 0 ∧ ∀ u v,tile.localFactor.pure j (h v) (g u) =
      z * algebraMap (K x) Ω (M u v) := by
  obtain ⟨d,motion,values⟩ := read
  exact (P.sample_of_digits x i j c M g h d motion values).projective tile live

end HeadPacketReads
end Holant.Channel.Filtration.Data.PhysicalLayout
