import Framework.Cone
import Framework.Partition

/-!
# Row tests at every width

The transfer class on a cut is finite exactly when a single power is
scalar on each invertible ordinary transfer. The outside test concerns
all transfers, including singular ones. The two answers determine the row.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Framework
open Structure Matrix

namespace Rows

variable {D : Type} [Fintype D] [DecidableEq D] (S : Submonoid (Matrix D D ℂ))

def InRowAt : Row → Prop
  | .F0 => (directions S).Finite ∧ ∀ X ∈ S, X ∈ boundary S
  | .F1 => (directions S).Finite ∧ ∃ X ∈ S, X ∉ boundary S
  | .I0 => (directions S).Infinite ∧ ∀ X ∈ S, X ∈ boundary S
  | .I1 => (directions S).Infinite ∧ ∃ X ∈ S, X ∉ boundary S

open scoped Classical in
def row : Row :=
  if (directions S).Finite then
    if ∀ X ∈ S, X ∈ boundary S then .F0 else .F1
  else
    if ∀ X ∈ S, X ∈ boundary S then .I0 else .I1

theorem row_iff (r : Row) : InRowAt S r ↔ row S = r := by
  classical
  unfold row
  cases r <;> by_cases hf : (directions S).Finite <;>
    by_cases hb : ∀ X ∈ S, X ∈ boundary S <;>
    simp [InRowAt, hf, hb, Set.Infinite] <;> grind

theorem partition : ∃! r, InRowAt S r :=
  ⟨row S, (row_iff S _).mpr rfl, fun r h => ((row_iff S r).mp h).symm⟩

theorem one_wire (F : Alphabet D) (r : Row) :
    InRow F r ↔ row (ordinaryMonoid F) = r := by
  rw [← row_iff]
  cases r <;> simp only [InRowAt, InRow, one_wire_classes, one_wire_boundary] <;> rfl

variable (K : Type*) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
variable [Nonempty D]

theorem infinite_test (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (directions S).Infinite ↔ ∃ X ∈ S, IsUnit X ∧ ¬Projective.FiniteOrder X := by
  unfold Set.Infinite directions
  rw [Projective.finite_iff K (units S) (fun _ h => h.2) (fun _ h => coeff _ h.1)]
  push Not
  exact ⟨fun ⟨X, h, hn⟩ => ⟨X,h.1,h.2,hn⟩,fun ⟨X,h,u,hn⟩ => ⟨X,⟨h,u⟩,hn⟩⟩

theorem power_test (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (directions S).Finite ↔
      ∀ A ∈ S, IsUnit A → ∃ c : ℂ, c ≠ 0 ∧
        A ^ Torsion.limit K (Fintype.card (D × D)) = c • (1 : Matrix D D ℂ) := by
  unfold directions
  rw [Projective.uniform K (units S) (fun _ h => h.2) (fun _ h => coeff _ h.1)]
  exact ⟨fun h A ha u => h _ ⟨ha,u⟩,fun h A ha => h _ ha.1 ha.2⟩

/-- A finite projective table contains an actual inverse direction for
each invertible entry, even if no inverse was specified as a generator. -/
theorem inverse_of_finite (fin : (directions S).Finite) {M : Matrix D D ℂ}
    (hm : M ∈ units S) : ∃ N ∈ units S, scalarOrbit N = scalarOrbit M⁻¹ := by
  have det := (Matrix.isUnit_iff_isUnit_det _).mp hm.2
  have inv : M⁻¹ ∈ boundary S := by
    let u := Matrix.nonsingInvUnit M det
    exact closed_inv u (include_unit hm)
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_nonsing_inv_det M det)).ne_zero
  obtain ⟨_, ⟨N,hN,rfl⟩, c, hc, he⟩ := (finite_boundary fin nz).mp inv
  exact ⟨N,hN,scalarOrbit_eq_iff.mpr ⟨c,hc,he⟩⟩

end Rows

namespace Cut

variable {D ι : Type} (F : Alphabet D)

private def wireIndex (ι : Type) : (Σ _ : ι, Fin 2) ≃ (ι × Bool) where
  toFun a := (a.1, decide (a.2 = 1))
  invFun z := ⟨z.1, if z.2 then 1 else 0⟩
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl
  right_inv := by rintro ⟨i,_ | _⟩ <;> rfl

private def wires (ι : Type) : Wiring F.degree ι Empty (ι × Bool) where
  label _ := none
  pin := (wireIndex ι).trans (Equiv.emptySum (Empty × Bool) (ι × Bool)).symm

variable [Fintype D] [DecidableEq D] (ι : Type) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem identity : (1 : Matrix (ι → D) (ι → D) ℂ) ∈ ordinary F ι := by
  refine ⟨Diagram.ofWiring (wires F ι), ?_⟩
  ext x y
  rw [transfer, Matrix.of_apply, Diagram.eval_ofWiring, Wiring.eval, Fintype.sum_unique,
    Wiring.term, Matrix.one_apply]
  change (∏ i, if x i = y i then (1 : ℂ) else 0) = _
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

def transfers : Submonoid (Matrix (ι → D) (ι → D) ℂ) where
  carrier := ordinary F ι
  one_mem' := identity F ι
  mul_mem' := mul

theorem defined : ∀ A ∈ transfers F ι, Torsion.Defined (Coordinates.subfield F) A := by
  rintro _ ⟨G, rfl⟩
  exact from_field G

theorem row_infinite [Nonempty D] :
    (Rows.directions (transfers F ι)).Infinite ↔
    ∃ G : Open F ι, IsUnit (transfer G) ∧ ¬Projective.FiniteOrder (transfer G) := by
  rw [Rows.infinite_test _ _ (defined F ι)]
  exact ⟨fun ⟨_, ⟨G,e⟩, u, h⟩ => ⟨G, e.symm ▸ u, e.symm ▸ h⟩,
    fun ⟨G, u,h⟩ => ⟨_,⟨G,rfl⟩,u,h⟩⟩

theorem row_finite [Nonempty D] :
    (Rows.directions (transfers F ι)).Finite ↔
      ∀ G : Open F ι, IsUnit (transfer G) → ∃ c : ℂ, c ≠ 0 ∧
        transfer G ^ Torsion.limit (Coordinates.subfield F)
          (Fintype.card ((ι → D) × (ι → D))) = c • 1 := by
  rw [Rows.power_test _ _ (defined F ι)]
  constructor
  · exact fun h G u => h _ ⟨G,rfl⟩ u
  · rintro h _ ⟨G,rfl⟩
    exact h G

end Cut

section
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

/-- The one-wire record and any collection of further cuts form a
disjoint refinement. Finite sets of widths suffice for any fixed list. -/
theorem refinement (w : Finset ℕ) :
    ∃! data : ((Row × Column) × Option ℕ) × (w → Row),
      ClassifiedAt F data.1.1 data.1.2 ∧
      ∀ t : w, Rows.InRowAt (Cut.transfers F (Fin t.val)) (data.2 t) := by
  obtain ⟨x,hx,huniq⟩ := partition F
  refine ⟨(x,fun t => Rows.row (Cut.transfers F (Fin t.val))),
    ⟨hx,fun t => (Rows.row_iff _ _).mpr rfl⟩,fun y hy => ?_⟩
  exact Prod.ext (huniq y.1 hy.1) (funext fun t => ((Rows.row_iff _ _).mp (hy.2 t)).symm)

end
end Holant.Framework
