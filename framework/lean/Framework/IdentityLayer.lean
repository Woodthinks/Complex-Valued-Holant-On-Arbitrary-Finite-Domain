import Framework.Synchronized

/-! At fixed arity and degree, homogeneous tests on all ordinary diagrams reduce to a single span calculation for the synchronized alphabet. A failed calculation has an ordinary witness. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Copies
open Interpolation

variable {D B I : Type} (n : ℕ)

theorem homogeneous (P : MvPolynomial I ℂ)
    (h : ∀ x (c : ℂ), MvPolynomial.eval (c • x) P=c^n * MvPolynomial.eval x P) :
    ∃ L : Module.Dual ℂ ((Fin n → I) → ℂ), ∀ x, MvPolynomial.eval x P=L (power n x) := by
  obtain ⟨L,k⟩ := line_linear P n
  refine ⟨L,fun x => ?_⟩
  have he : line x P=Polynomial.C (MvPolynomial.eval x P)*Polynomial.X^n := by
    apply Polynomial.funext
    intro c
    rw [eval_line,h,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      mul_comm]
  rw [← k,he,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]

variable [Fintype D] [DecidableEq D] (F : Alphabet D) (B : Type)

def unpack (D : Type) :=
  LinearEquiv.funCongrLeft ℂ ℂ (swap B D n).symm

theorem table (G : Diagram F B) :
    unpack n B D (copy n F G).eval=power n G.eval := by
  funext j
  exact evaluate n F G ((swap B D n).symm j)

theorem span_eq :
    (Spaces.on (alphabet n F) B).map (unpack n B D).toLinearMap=
    layer (Set.range (fun G : Diagram F B => G.eval)) n := by
  rw [Spaces.on,Submodule.map_span,layer]
  apply congrArg (Submodule.span ℂ)
  ext u
  constructor
  · rintro ⟨_,⟨G,rfl⟩,rfl⟩
    obtain ⟨H,rfl⟩ := onto n F G
    exact ⟨_,⟨H,rfl⟩,(table n F B H).symm⟩
  rintro ⟨_,⟨G,rfl⟩,rfl⟩
  exact ⟨_,⟨copy n F G,rfl⟩,table n F B G⟩

theorem reduce (P : MvPolynomial (B → D) ℂ)
    (h : ∀ x (c : ℂ), MvPolynomial.eval (c • x) P=c^n * MvPolynomial.eval x P) :
    ∃ L : Module.Dual ℂ ((B → Fin n → D) → ℂ),
      (∀ G : Diagram F B, L (copy n F G).eval=MvPolynomial.eval G.eval P) ∧
      ((∀ G : Diagram F B, MvPolynomial.eval G.eval P=0) ↔
        Spaces.on (alphabet n F) B ≤ LinearMap.ker L) := by
  obtain ⟨f,k⟩ := homogeneous n P h
  let L := f.comp (unpack n B D).toLinearMap
  have e (G : Diagram F B) : L (copy n F G).eval=MvPolynomial.eval G.eval P := by
    rw [k,← table n F B G];rfl
  refine ⟨L,e,?_⟩
  rw [Spaces.on,Submodule.span_le]
  constructor
  · rintro t _ ⟨G,rfl⟩
    obtain ⟨H,rfl⟩ := onto n F G
    exact LinearMap.mem_ker.mpr ((e H).trans (t H))
  intro t G
  exact (e G).symm.trans (LinearMap.mem_ker.mp (t (Set.mem_range_self (copy n F G))))

end Holant.Framework.Copies
