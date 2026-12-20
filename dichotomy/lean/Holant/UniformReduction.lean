import Holant.UniformLift
import Holant.UniformClosed
import Holant.ScalarBookedNormalization
import Holant.ResidueTerminalAlgorithm

/-! One program handles all vertex tables of a fixed incidence format.
The closed tables are the output of the flag algorithm on the supplied
input. The promise on the complex lift is used only to prove correctness. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Integral UniformNormalMenus Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {F : Alphabet D} {T : Integral.Model F}
    {normal : (G : Instance F) → (k : Type) → [Field k] →
      Physical.Input k D (ports G) → Prop} {N : ℕ}

def Program (T : Integral.Model F) (N : ℕ) : Prop :=
  ∀ {X : Type} (enc : X → Word) (G : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (ρ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Index K) (i : D)
    (t : ∀ x, Physical.Input (K x) D (ports (G x))),
    Computes enc (fun x => Encoding.input (G x)) → Counts enc p →
    Data.InputData enc (fun x =>
      (start T (ρ x) (e.slot x) i (G x)).loadState (fun _ _ => i,t x)) →
    (∀ x, 0 < (G x).vertices) → (∀ x, N < p x) →
    (∀ x, Admissible (G x) (p x) (t x)) →
    e.Val enc (fun x => Packed.contract (Physical.pack (Many.ends (G x)) (t x)))

theorem reduce (solver : LP.Solver) (good : Sufficient normal N)
    (run : ClosedProgram T normal (fun _ => True)) : Program T N := by
  intro X enc G p K prime field count dec char ρ e i t hi hp data hv hl ht
  let S := fun x => (start T (ρ x) (e.slot x) i (G x)).loadState (fun _ _ => i,t x)
  let : ∀ x, DecidableEq (S x).C := fun x => wireEq (G x)
  have hd : Data.InputData enc S := data
  obtain ⟨z,hz,below⟩ := hd.reduce solver fun x => Physical.initial (S x).pin (S x).table i
  have read := run enc G p K ρ e i z hi hp hz (fun x => (below x).2)
    (fun x => good (G x) (hv x) (prime x).out (hl x) (t x) (z x).2 (ht x)
      (below x).1 (below x).2) (fun _ => trivial)
  refine read.cong fun x => ?_
  refine Eq.trans ?_ (Packed.Below.contract_eq (below x).1)
  simp only [S,Data.value,Data.loadState,start,Packed.contract]
  congr 1
  exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)

theorem uniform_program (solver : LP.Solver) (T : Integral.Model F) : ∃ N, Program T N := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  obtain ⟨menus⟩ := of_booked_covers hb hn (finite_coverExclusions D b M J R hn) frames covers
  obtain ⟨N,hN⟩ := threshold menus
  have run : RunsBookedTerminal (T := T) (b := b) (M := M) (N := J)
      (E := coverExclusions D b M J R hn) :=
    runs_terminal (T := T) (b := b) (M := M) (N := J) (R := R) (positive := hn)
  exact ⟨N,reduce solver hN (ClosedProgram.all (ClosedProgram.live (live_nonproduct hb run)))⟩

end Holant.Oracle.Modular.UniformResidue
