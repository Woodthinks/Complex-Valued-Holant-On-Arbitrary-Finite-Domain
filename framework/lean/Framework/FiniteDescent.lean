import Framework.Directions
import Framework.Compact

/-! Descent to finite projective directions. This is the structural
statement on transfer matrices. It also applies to an intermediate
monoid obtained by adjoining the projector and finitely many other
interpolated gates. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Structure
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S T : Submonoid (Matrix D D ℂ)} {X Y V Z : Matrix D R ℂ}

structure FiniteGroup (S : Submonoid (Matrix R R ℂ)) : Prop where
  row : InRowAt S .F0
  full : ∀ M ∈ S, M ≠ 0 → IsUnit M
  inverse : ∀ M ∈ S, M ≠ 0 → ∃ N ∈ S, ∃ c : ℂ, c ≠ 0 ∧ M*N=c • (1 : Matrix R R ℂ) ∧
    N*M=c • (1 : Matrix R R ℂ)

theorem finite_group [Nonempty R] {M : Submonoid (Matrix R R ℂ)}
    (fin : (directions M).Finite) (full : ∀ A ∈ M, A ≠ 0 → IsUnit A) : FiniteGroup M := by
  refine ⟨⟨fin,?_⟩,full,?_⟩
  · intro A m
    by_cases e : A=0
    · exact e.symm ▸ zero_mem M
    exact include_unit ⟨m,full A m e⟩
  · intro A m ne
    obtain ⟨n,k,c,h,e⟩ := Projective.order_of_finite (units M)
      (fun _ a => a.2) fin (A := A) ⟨m,full _ m ne⟩
    exact ⟨A^(n-1),M.pow_mem m _,c,h,by rw [← pow_succ',Nat.sub_add_cancel k,e],
      by rw [← pow_succ,Nat.sub_add_cancel k,e]⟩

namespace Frame

theorem restrict (f : Frame S X Y) (le : T ≤ S) (p : X*Yᵀ ∈ T) :
    Frame T X Y := ⟨f.pair,p,fun W w => f.least W (le w)⟩

variable [Nonempty R]

theorem controls (f : Frame S X Y) (g : Frame S V Z)
    (sat : Saturated S) (det : Detected S) : Controlled S Y V :=
  f.controlled g det ((f.saturated sat).finite f.full)

theorem intermediate (f : Frame S X Y) (sat : Saturated S) (le : T ≤ S)
    (p : X*Yᵀ ∈ T) : FiniteGroup (f.restrict le p).corner := by
  have sub : (f.restrict le p).corner ≤ f.corner := fun _ h => le h
  refine finite_group (((f.saturated sat).finite f.full).subset ?_) (f.restrict le p).full
  rintro _ ⟨A,a,rfl⟩
  exact ⟨A,⟨sub a.1,a.2⟩,rfl⟩

theorem four (f : Frame S X Y) (sat : Saturated S) (det : Detected S)
    (tr : ∀ M ∈ S, Mᵀ ∈ S) :
    Controlled S Y X ∧ Controlled S Y Y ∧ Controlled S X X ∧ Controlled S X Y := by
  let g := f.swap tr
  exact ⟨f.controls f sat det,f.controls g sat det,g.controls f sat det,g.controls g sat det⟩

end Frame

variable [Nonempty D]

/-- All four endpoint choices use the same rank, and the through
orientation forms a finite group modulo nonzero scalars. -/
theorem finite_descent (h : Nondegenerate S) (tr : ∀ M ∈ S, Mᵀ ∈ S) :
    ∃ r : ℕ, 0 < r ∧ ∃ X Y : Matrix D (Fin r) ℂ, ∃ f : Frame (total S) X Y,
      (X*Yᵀ).rank = r ∧ (X*Yᵀ)*(X*Yᵀ) = X*Yᵀ ∧
      Controlled (total S) Y X ∧ Controlled (total S) Y Y ∧
      Controlled (total S) X X ∧ Controlled (total S) X Y ∧
      ∀ T : Submonoid (Matrix D D ℂ), ∀ le : T ≤ total S, ∀ p : X*Yᵀ ∈ T,
        FiniteGroup (f.restrict le p).corner := by
  have s := total_saturated S
  have t := h.total_detected
  obtain ⟨E,m⟩ := minimum s t
  obtain ⟨X,Y,f,e⟩ := m.frame
  let _ : Nonempty (Fin E.rank) := ⟨⟨0,m.pos⟩⟩
  obtain ⟨a,b,c,d⟩ := f.four s t (fun _ => transpose_total tr)
  exact ⟨E.rank,m.pos,X,Y,f,congrArg Matrix.rank e.symm,by rw [← e,m.idempotent],
    a,b,c,d,fun _ => f.intermediate s⟩

theorem Frame.rank_bounds {r : ℕ} {X Y : Matrix D (Fin r) ℂ} (f : Frame (total S) X Y)
    (K : Type*) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (∀ A ∈ S, A ≠ 0 → r ≤ A.rank) ∧ ((directions S).Infinite → 2*r ≤ Fintype.card D) := by
  constructor
  · intro A a ne
    simpa only [Fintype.card_fin] using f.least A (sub_total S a) ne
  · intro inf
    obtain ⟨P,p,hp,le,_⟩ := (infinite_iff_small S K coeff).mp inf
    have b := f.least P (boundary_total p) (fun hz => hp.ne' ((Rank.zero_iff _).mpr hz))
    rw [Fintype.card_fin] at b
    omega

end Holant.Framework.Rows
