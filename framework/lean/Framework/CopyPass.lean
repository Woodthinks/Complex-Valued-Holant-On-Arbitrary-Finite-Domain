import Framework.NullCover

/-! The tractable-side example inside Q. Below the marked arity
ordinary outputs factor. At four ports the cover functional vanishes. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Examples
open Structure BinaryFactors BinaryCode
variable {v e : ℕ}

theorem copy_pass_ordinary (r : Row) (G : Graph .copy v e Port) :
    Directed.PassesBase (eval r G) := by
  by_cases a : (marked G).Nonempty
  · obtain ⟨c,u⟩ := exposed G a (by decide)
    let f := fun x => (↑(G.eval (X r .copy) x : ℕ):ℂ)*c
    have k : eval r G=lifted f := by
      funext x
      rw [factor,u,Pi.smul_apply,smul_eq_mul,lifted]
      dsimp only [f]
      rw [mul_assoc]
      rfl
    rw [k]
    exact null_pass _
  have t := small r (by decide : Kind.copy ≠ .hard) (Finset.not_nonempty_iff_eq_empty.mp a)
  exact passes_pairing ((t.rename Directed.order.symm).pairing ⟨2,rfl⟩)

theorem copy_pass (r : Row) : Directed.Passes (lang r .copy) := by
  intro G
  rw [original G]
  exact copy_pass_ordinary _ _

end Holant.Framework.Examples
