import Holant.ShapeCut

/-! A balanced source closes all adjoints using ordinary cuts. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Holant.Interpolation Invariant Gauge Matrix
variable {D : Type} [Fintype D] [DecidableEq D] {T : Four D}

def start (T : Four D) := Set.range (padded T)

omit [Fintype D] in
theorem start_one (T : Four D) : 1 ∈ start T := ⟨false,rfl⟩

omit [Fintype D] in
theorem start_gate (T : Four D) : physical T ∈ start T := ⟨true,rfl⟩

namespace Cut
omit [Fintype D] [DecidableEq D] in
theorem match_iff (x y : State base D) (u v : Bool → D) :
    merge u v = merge (line y) (line x) ↔ x = line.symm v ∧ line.symm u = y := by
  change mergeEquiv (u,v) = mergeEquiv (line y,line x) ↔ _
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq,← line.injective.eq_iff (a := x),
    ← line.injective.eq_iff (a := line.symm u),Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,eq_comm (a := line x),and_comm]

theorem cut_value (T : Four D) (s : CutIndex) :
    (shape s).value (padded T) = (physical (cutTable T s))ᵀ := by
  ext x y
  rw [Block.value,Matrix.of_apply,Matrix.transpose_apply,physical_line,cutTable_formula]
  apply Fintype.sum_equiv (words s.1) _ _
  intro z
  rw [Fintype.prod_option,Fintype.prod_option]
  simp only [match_iff]
  have i : padded T ((shape s).label none) = 1 := rfl
  have j : padded T ((shape s).label (some none)) = 1 := rfl
  have k (a : Fin s.1) : padded T ((shape s).label (some (some a))) = physical T := rfl
  simp only [i,j,k,in_fresh,in_old,out_fresh,out_old,out_sheet,Matrix.one_apply,physical_line,
    Equiv.apply_symm_apply,ite_mul,one_mul,zero_mul,ite_and]

theorem realization (T : Four D) (s : CutIndex) :
    Shape (start T) base (physical (cutTable T s))ᵀ := by
  let J : Block base base (pins s.1) (Sites s.1) (Gate base D) :=
    ⟨padded T ∘ (shape s).label,(shape s).entry,(shape s).exit⟩
  exact ⟨_,inferInstance,_,J,fun w => ⟨(shape s).label w,rfl⟩,cut_value T s⟩

end Cut

theorem balanced_gate (h : Holant.Directed.Balanced T) :
    OpenCone (start T) base (physical T)ᴴ := by
  let f : Four D → State base D × State base D → ℂ := fun V => tab (physical V)ᵀ
  apply cone_substitution (f := f) (fun i => Regular.var _) (fun _ _ a => ⟨a,rfl⟩)
    _ (conjugate_in_cone h)
  rintro _ ⟨s,rfl⟩
  exact (Cut.realization T s).openCone

theorem balanced_start (h : Holant.Directed.Balanced T) :
    ∀ M ∈ start T, OpenCone (start T) base Mᴴ := by
  rintro _ ⟨_|_,rfl⟩
  · change OpenCone (start T) base (1 : Gate base D)ᴴ
    rw [Matrix.conjTranspose_one]
    exact (one_shape (start_one T)).openCone
  · exact balanced_gate h

end Holant.Cook.Directed
