import Holant.MachineWeylAlgebraic
import Holant.MachineWeylRename
import Holant.MachineWeylSpecialization
import Holant.ClassicalFiniteMenu

/-! A finite menu of bounded registered line tables has a single finite
algebraic palette for both inverse Weyl frames and all character values.
The palette is chosen before the graph and its labels are known. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart.Weyl

open Matrix Pauli.FiniteForm
open scoped Classical

private abbrev TableCode (L : Menu) (d : ℕ) :=
  Σ n : Fin (d+1), Σ m : Fin (d^2+1), Given (Fin n.val) (Fin m.val) → L.values

private def TableCode.register {L : Menu} {d : ℕ} (a : TableCode L d) :
    Fin a.2.1.val → Matrix (Fin a.1.val × Fin a.1.val) (Fin a.1.val × Fin a.1.val) ℂ :=
  cut (Subtype.val ∘ a.2.2)

theorem chart_palette (L : Menu) (d : ℕ) :
    ∃ N : Menu, ∀ (D I : Type) [Fintype D] [DecidableEq D] [Fintype I]
      (Q : I → Matrix (D × D) (D × D) ℂ),
      Fintype.card D ≤ d → Fintype.card I ≤ d^2 →
      (∀ i x y, Q i x y ∈ L.values) → Applicable d Q →
      ∃ A : AlgebraicChart d Q, ∀ i, pack A.U A.V A.P.val i ∈ N.values := by
  let _ := L.finite.fintype
  let Code := {x : TableCode L d // Applicable d x.register}
  have hAlg (a : Code) : ∀ i x y, IsAlgebraic ℚ (a.val.register i x y) := by
    intro i x y
    exact L.algebraic _ (a.val.2.2 (i,x,y)).property
  let W (a : Code) : AlgebraicChart d a.val.register := Classical.choice (algebraic_chart (hAlg a) a.property)
  let N : Menu :=
    { values := ⋃ a : Code, Set.range (pack (W a).U (W a).V (W a).P.val)
      finite := Set.finite_iUnion (fun _ => Set.finite_range _)
      algebraic := by
        intro z hz
        obtain ⟨a,i,rfl⟩ := Set.mem_iUnion.mp hz
        exact (W a).entry i }
  refine ⟨N,?_⟩
  intro D I _ _ _ Q hd hi he hQ
  let n : Fin (d+1) := ⟨Fintype.card D,Nat.lt_succ_of_le hd⟩
  let m : Fin (d^2+1) := ⟨Fintype.card I,Nat.lt_succ_of_le hi⟩
  let e : Fin n.val ≃ D := (Fintype.equivFin D).symm
  let f : Fin m.val ≃ I := (Fintype.equivFin I).symm
  let a : TableCode L d := ⟨n,m,fun p => ⟨Weyl.reframe e Q (f p.1) p.2.1 p.2.2,
    he (f p.1) ((e.prodCongr e) p.2.1) ((e.prodCongr e) p.2.2)⟩⟩
  have hRe : Applicable d a.register := (hQ.reframe e).cover (fun i => ⟨f.symm i,by
    change Weyl.reframe e Q i = Weyl.reframe e Q (f (f.symm i))
    rw [Equiv.apply_symm_apply]⟩)
  let c : Code := ⟨a,hRe⟩
  let A := W c
  have eq (i : Fin m.val) : Weyl.reframe e.symm a.register i = Q (f i) := by
    ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
    change Q (f i) (e (e.symm x₁),e (e.symm x₂)) (e (e.symm y₁),e (e.symm y₂)) = _
    simp only [Equiv.apply_symm_apply]
  have hc := (A.coord.reframe e.symm).cover (fun i => ⟨f i,eq i⟩)
  let C : AlgebraicChart d Q :=
    { G := A.G, B := A.B, sizeG := A.sizeG, sizeB := A.sizeB, U := A.U.submatrix e.symm id,
      V := A.V.submatrix id e.symm, P := A.P, coord := hc,
      entry := by
        rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩)
        · exact A.entry (.inl (e.symm i,j))
        · exact A.entry (.inr (.inl (i,e.symm j)))
        · exact A.entry (.inr (.inr (i,j))) }
  refine ⟨C,?_⟩
  rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩)
  · exact Set.mem_iUnion.mpr ⟨c,⟨.inl (e.symm i,j),rfl⟩⟩
  · exact Set.mem_iUnion.mpr ⟨c,⟨.inr (.inl (i,e.symm j)),rfl⟩⟩
  · exact Set.mem_iUnion.mpr ⟨c,⟨.inr (.inr (i,j)),rfl⟩⟩

end Holant.Oracle.Chart.Weyl
