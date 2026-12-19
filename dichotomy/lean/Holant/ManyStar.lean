import Holant.ManyCone
import Holant.ShapeCut

/-! The two marked equality vertices expose an adjoint on arbitrary colors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Invariant Matrix
open Holant.Interpolation (cone_substitution Regular tab)
open Cook.Directed.Cut (Sites incoming outgoing)

variable {C D : Type}
abbrev root (C : Type) : Bundle C where
  port _ := Unit

def line : State (root C) D ≃ (C → D) where
  toFun x c := x c ()
  invFun x c _ := x c
  left_inv _ := rfl
  right_inv _ := rfl

def physical (T : Op C D) : Gate (root C) D := Matrix.of fun x y => T (line x) (line y)

def embed (T : Entry C D → ℂ) : Gate (root C) D :=
  Matrix.of fun x y => T (line y,line x)

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {T : Op C D}

def padded (T : Op C D) (b : Bool) : Gate (root C) D := if b then physical T else 1

def start (T : Op C D) := Set.range (padded T)

omit [Fintype D] [DecidableEq C] in
theorem start_one (T : Op C D) : 1 ∈ start T := ⟨false,rfl⟩

omit [Fintype D] [DecidableEq C] in
theorem start_gate (T : Op C D) : physical T ∈ start T := ⟨true,rfl⟩

namespace Cut

def pins (C : Type) (n : ℕ) : Bundle C where
  port _ := Option (Fin n)

def shape (s : CutIndex C) : Block (root C) (root C) (pins C s.1) (Sites s.1) Bool where
  label
    | some (some _) => true
    | _ => false
  entry _ := incoming
  exit c := outgoing (s.2 c)

def words (n : ℕ) : State (pins C n) D ≃ Words C (Option (Fin n)) D where
  toFun x i c := x c i
  invFun x c i := x i c
  left_inv _ := rfl
  right_inv _ := rfl

variable (s : CutIndex C) (x y : State (root C) D) (z : State (pins C s.1) D)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem in_fresh : Block.coordinates (shape s).entry z x none = x := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem in_old (i : Option (Fin s.1)) :
    Block.coordinates (shape s).entry z x (some i) = line.symm (words _ z i) := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem out_fresh :
    Block.coordinates (shape s).exit z y none = line.symm (shuffle s.2 (words _ z) none) := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem out_old :
    Block.coordinates (shape s).exit z y (some none) = y := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem out_sheet (i : Fin s.1) :
    Block.coordinates (shape s).exit z y (some (some i)) =
      line.symm (shuffle s.2 (words _ z) (some i)) := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem match_iff (u v : C → D) :
    u = line y ∧ v = line x ↔ x = line.symm v ∧ line.symm u = y := by
  rw [← line.injective.eq_iff (a := x),← line.injective.eq_iff (a := line.symm u),
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,eq_comm (a := line x),and_comm]

theorem cut_value (T : Op C D) (s : CutIndex C) :
    (shape s).value (padded T) = embed (cutTable T s) := by
  ext x y
  rw [Block.value,Matrix.of_apply,embed,Matrix.of_apply,cutTable_formula]
  apply Fintype.sum_equiv (words s.1) _ _
  intro z
  rw [Fintype.prod_option,Fintype.prod_option]
  simp only [match_iff]
  have i : padded T ((shape s).label none) = 1 := rfl
  have j : padded T ((shape s).label (some none)) = 1 := rfl
  have k (a : Fin s.1) : padded T ((shape s).label (some (some a))) = physical T := rfl
  simp only [i,j,k,in_fresh,in_old,out_fresh,out_old,out_sheet,Matrix.one_apply,physical,
    Matrix.of_apply,Equiv.apply_symm_apply,ite_mul,one_mul,zero_mul,ite_and]

theorem realization (T : Op C D) (s : CutIndex C) :
    Shape (start T) (root C) (embed (cutTable T s)) := by
  let J : Block (root C) (root C) (pins C s.1) (Sites s.1) (Gate (root C) D) :=
    ⟨padded T ∘ (shape s).label,(shape s).entry,(shape s).exit⟩
  exact ⟨_,inferInstance,_,J,fun w => ⟨(shape s).label w,rfl⟩,cut_value T s⟩

end Cut

theorem balanced_gate (h : Balanced T) :
    OpenCone (start T) (root C) (physical T)ᴴ := by
  let f : (Entry C D → ℂ) → State (root C) D × State (root C) D → ℂ := fun V => tab (embed V)
  apply cone_substitution (f := f) (fun i => Regular.var _) (fun _ _ a => ⟨a,rfl⟩)
    _ (conjugate_in_cone h)
  rintro _ ⟨s,rfl⟩
  exact (Cut.realization T s).openCone

theorem balanced_start (h : Balanced T) :
    ∀ M ∈ start T, OpenCone (start T) (root C) Mᴴ := by
  rintro _ ⟨_|_,rfl⟩
  · change OpenCone (start T) (root C) (1 : Gate (root C) D)ᴴ
    rw [Matrix.conjTranspose_one]
    exact (one_shape (start_one T)).openCone
  · exact balanced_gate h

end Holant.Many
