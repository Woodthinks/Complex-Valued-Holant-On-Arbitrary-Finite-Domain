import Holant.MachineTerminalFibreValidity
import Holant.MachineWeylReindex

/-! Reorder the actual per-slot product gauge into the registered
positions and the two physical ends of every pure factor. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {K R J : Type} [Field K] [Fintype R] [Fintype J]
  {D : R → Type} {A H : J → Type} [∀ i, Fintype (D i)]
  [∀ j, Fintype (A j)] [∀ j, Fintype (H j)]

def TileAxes (D : R → Type) (A H : J → Type) : R ⊕ (J ⊕ J) → Type
  | .inl i => D i
  | .inr (.inl j) => A j
  | .inr (.inr j) => H j

instance tileAxes_finite (i : R ⊕ (J ⊕ J)) : Fintype (TileAxes D A H i) := by
  rcases i with i|j|j
  · exact inferInstanceAs (Fintype (D i))
  · exact inferInstanceAs (Fintype (A j))
  · exact inferInstanceAs (Fintype (H j))

def tileWord (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) : ∀ i,TileAxes D A H i
  | .inl i => r i
  | .inr (.inl j) => x j
  | .inr (.inr j) => y j

def tileWords : (∀ i,TileAxes D A H i) ≃ (∀ i,D i) × ((∀ j,A j) × (∀ j,H j)) where
  toFun z := (fun i => z (.inl i),(fun j => z (.inr (.inl j)),fun j => z (.inr (.inr j))))
  invFun z := tileWord z.1 z.2.1 z.2.2
  left_inv z := by funext i; rcases i with i|i|i <;> rfl
  right_inv _ := rfl

def tileMatrices (U : ∀ i, Matrix (D i) (D i) K) (S : ∀ j, Matrix (A j) (A j) K)
    (T : ∀ j, Matrix (H j) (H j) K) : ∀ i, Matrix (TileAxes D A H i) (TileAxes D A H i) K
  | .inl i => U i
  | .inr (.inl j) => S j
  | .inr (.inr j) => T j

theorem tileChange_kron (U : ∀ i, Matrix (D i) (D i) K) (S : ∀ j, Matrix (A j) (A j) K)
    (T : ∀ j, Matrix (H j) (H j) K) (f : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) :
    (kron (tileMatrices U S T) *ᵥ fun z =>
      f ((tileWords z).1) ((tileWords z).2.1) ((tileWords z).2.2)) (tileWord r x y) =
      tileChange U S T f r x y := by
  let value (z : (∀ i,D i) × ((∀ j,A j) × (∀ j,H j))) :=
    kron (tileMatrices U S T) (tileWord r x y) (tileWord z.1 z.2.1 z.2.2) * f z.1 z.2.1 z.2.2
  calc
    _ = ∑ z,value z := by
      apply Fintype.sum_equiv tileWords
      intro z
      change kron (tileMatrices U S T) (tileWord r x y) z * _ =
        kron (tileMatrices U S T) (tileWord r x y) (tileWords.symm (tileWords z)) * _
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold tileChange
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp only [value,kron,Matrix.of_apply,Fintype.prod_sum_type,tileMatrices,tileWord,
        Finset.prod_mul_distrib]

variable {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]

theorem tileChange_reindexed (p : R ⊕ (J ⊕ J) ≃ I) (u : ∀ j,B (p j) ≃ TileAxes D A H j)
    (U : ∀ i, Matrix (D i) (D i) K) (S : ∀ j, Matrix (A j) (A j) K)
    (T : ∀ j, Matrix (H j) (H j) K)
    (f : (∀ i,B i) → K) (a : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (source : ∀ r x y, f ((positions p u).symm (tileWord r x y)) = a r x y)
    (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) :
    (kron ((Equiv.piCongrLeft (fun i => Matrix (B i) (B i) K) p)
        (fun j => (tileMatrices U S T j).submatrix (u j) (u j))) *ᵥ f)
      ((positions p u).symm (tileWord r x y)) = tileChange U S T a r x y := by
  let e := positions p u
  have h := reindexed_action (positions p u) (kron (tileMatrices U S T)) f
  rw [kron_reindex] at h
  have eq := congrFun h (e.symm (tileWord r x y))
  have sub : f ∘ e.symm = fun z => a (tileWords z).1 (tileWords z).2.1 (tileWords z).2.2 := by
    funext z
    obtain ⟨⟨r,x,y⟩,rfl⟩ := tileWords.symm.surjective z
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact source r x y
  rw [sub] at eq
  simp only [e,Function.comp_apply,Equiv.apply_symm_apply] at eq
  exact eq.symm.trans (tileChange_kron U S T a r x y)

/-- Diagonal valuation units on the pure letters can be absorbed into the
two sides of the pair matrix. The registered function stays in the same
test family. -/
def toralPair (s : ∀ j,A j → Kˣ) (t : ∀ j,H j → Kˣ)
    (M : ∀ j, Matrix (H j) (A j) K) (j : J) : Matrix (H j) (A j) K :=
  fun y x => (t j y : K) * M j y x * (s j x : K)

omit [Fintype J] [(j : J) → Fintype (A j)] [(j : J) → Fintype (H j)] in
theorem toralPair_live (s : ∀ j,A j → Kˣ) (t : ∀ j,H j → Kˣ)
    (M : ∀ j, Matrix (H j) (A j) K) (j : J) (live : M j ≠ 0) : toralPair s t M j ≠ 0 := by
  intro zero
  apply live
  ext y x
  have h := congrArg (fun L : Matrix (H j) (A j) K => L y x) zero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (s j x).ne_zero)).resolve_left (t j y).ne_zero

omit [Fintype R] [(i : R) → Fintype (D i)] [(j : J) → Fintype (A j)] [(j : J) → Fintype (H j)] in
theorem native_toral_rows (s : ∀ j,A j → Kˣ) (t : ∀ j,H j → Kˣ)
    (M : ∀ j, Matrix (H j) (A j) K) (g : (∀ i,D i) → K) (c : Kˣ)
    (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) :
    (c : K) * (∏ j,(s j (x j) : K) * (t j (y j) : K)) * (g r * ∏ j,M j (y j) (x j)) =
      (c : K) * (g r * ∏ j,toralPair s t M j (y j) (x j)) := by
  simp only [toralPair,Finset.prod_mul_distrib]
  ring

theorem tileChange_scale (U : ∀ i, Matrix (D i) (D i) K) (S : ∀ j, Matrix (A j) (A j) K)
    (T : ∀ j, Matrix (H j) (H j) K) (a : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (c : K) (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j) :
    tileChange U S T (fun r x y => c * a r x y) r x y = c * tileChange U S T a r x y := by
  simp only [tileChange,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.TerminalComparison
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Fibre K} {v : Fin B.reg.v}
  {Tag : Fin (B.reg.r v) → Type} [∀ i,Nonempty (Tag i)]

/-- Construct the numerical comparison from the original registered test
and the native ket. Its toral units are absorbed into the pure matrices
before doing the terminal change of chart. -/
def of_toral
    (old : ∀ i,Tag i → Relay.Label (Port B.reg.p B.reg.D v i) Ω)
    (reg : State B.reg.p B.reg.D v → Ω) (tested : Tested old reg)
    (U V : ∀ i,Matrix (Port B.reg.p B.reg.D v i) (Port B.reg.p B.reg.D v i) Ω)
    (uv : ∀ i,U i * V i = 1) (vu : ∀ i,V i * U i = 1)
    (labels : ∀ i j,resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = 0 ∨
      ∃ q,resolution B.reg.p (B.reg.change (algebraMap K Ω)) v i j = moved U V old i q)
    (S S' : ∀ j,Matrix (B.A v j) (B.A v j) Ω) (T T' : ∀ j,Matrix (B.H v j) (B.H v j) Ω)
    (ss : ∀ j,S' j * S j = 1) (tt : ∀ j,T' j * T j = 1)
    (M : ∀ j,Matrix (B.H v j) (B.A v j) Ω) (live : ∀ j,M j ≠ 0)
    (s : ∀ j,B.A v j → Ωˣ) (t : ∀ j,B.H v j → Ωˣ) (c q : Ωˣ)
    (a : State B.reg.p B.reg.D v → (∀ j,B.A v j) → (∀ j,B.H v j) → Ω)
    (native : ∀ r x y,a r x y = (c : Ω) * (reg r * ∏ j,toralPair s t M j (y j) (x j)))
    (read : ∀ r x y,(algebraMap K Ω) (B.data v r x y) = (q : Ω) * tileChange U S T a r x y) :
    TerminalComparison B Ω v where
  Tag := Tag
  old := old
  registered := reg
  regTest := tested
  slot := U
  unslot := V
  slot_inv := uv
  unslot_inv := vu
  label := labels
  first := S
  last := T
  unfirst := S'
  unlast := T'
  undo_first := ss
  undo_last := tt
  pure := toralPair s t M
  pure_live j := toralPair_live s t M j (live j)
  scalar := (q : Ω) * (c : Ω)
  scalar_live := mul_ne_zero q.ne_zero c.ne_zero
  coefficients r x y := by
    have eq : a = fun r x y => (c : Ω) * (reg r * ∏ j,toralPair s t M j (y j) (x j)) :=
      funext fun r => funext fun x => funext fun y => native r x y
    rw [read,eq,tileChange_scale,← mul_assoc]

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.TerminalComparison
