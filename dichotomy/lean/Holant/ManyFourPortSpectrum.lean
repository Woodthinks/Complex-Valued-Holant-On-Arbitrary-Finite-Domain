import Holant.ManyFourPort
import Holant.ChannelDiagram
import Holant.Orders

/-! The spectral trace test on a four-port cone already has a witness among
the actual gadgets. The exponent can be fixed for the entire alphabet. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Matrix Interpolation

namespace Spectrum

variable {I X : Type} [Fintype X] [DecidableEq X]

theorem traceGap_regular {A : (I → ℂ) → Matrix X X ℂ}
    (h : ∀ i j, Regular (fun t => A t i j)) (m : ℕ) :
    Regular (fun t => traceGap (A t) m) := by
  have power (n : ℕ) : ∀ i j, Regular (fun t => (A t ^ n) i j) := by
    induction n with
    | zero => simpa only [pow_zero] using fun i j => Regular.const ((1 : Matrix X X ℂ) i j)
    | succ n ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact Regular.sum fun k => (ih i k).mul (h k j)
  have tr (n : ℕ) : Regular (fun t => trace (A t ^ n)) := Regular.sum fun i => power n i i
  exact ((tr m).mul (tr (3*m))).sub ((tr (2*m)).pow 2)

theorem traceGap_smul (A : Matrix X X ℂ) (a : ℂ) (m : ℕ) :
    traceGap (a • A) m = (a^m)^4 * traceGap A m := by
  simp only [traceGap, smul_pow, Matrix.trace_smul, smul_eq_mul]
  rw [Nat.mul_comm 2 m, Nat.mul_comm 3 m, pow_mul a m 2, pow_mul a m 3]
  ring

end Spectrum

namespace Many
open Cook.Directed

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem traceGap_gadget {T : Four D}
    (h : cone {t | ∃ H : Gadget F, H.eval = t} T) {m : ℕ}
    (hn : Spectrum.traceGap (Channel.diagramMatrix T) m ≠ 0) :
    ∃ H : Gadget F, Spectrum.traceGap (Orders.transfer H) m ≠ 0 := by
  by_contra! hh
  apply hn
  have hr : Regular (fun t : Four D => Spectrum.traceGap (Channel.diagramMatrix t) m) :=
    Spectrum.traceGap_regular (fun _ _ => Regular.var _) _
  apply hr.transfer h
  rintro _ ⟨a,_,⟨H,rfl⟩,rfl⟩
  have he : Channel.diagramMatrix (a • H.eval) = a • Orders.transfer H := rfl
  rw [he, Spectrum.traceGap_smul, hh, mul_zero]

/-- A packed four-port cone witness with a nonzero common trace test yields
an ordinary gadget with a non-torsion ratio of nonzero transfer eigenvalues. -/
theorem block_nontorsion_gadget (G : Instance F) {B : Bundle (Color G)}
    (q : ((Σ c, B.port c) × Bool) ≃ Port) {M : Gate B D}
    (h : OpenCone (start (network G)) B M)
    (hn : Spectrum.traceGap (Channel.diagramMatrix (blockTable q M)) (Orders.commonExponent F) ≠ 0) :
    ∃ H : Gadget F, ∃ x ∈ (Orders.transfer H).charpoly.roots,
      ∃ y ∈ (Orders.transfer H).charpoly.roots,
        x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℕ, 0 < k → (x / y) ^ k ≠ 1 := by
  obtain ⟨H,hH⟩ := traceGap_gadget (openCone_four_port G q h) hn
  exact ⟨H, Orders.transfer_nontorsion H hH⟩

end Many
end Holant
