import Holant.ClassicalLiftGate
import Holant.ClassicalRouteLines
import Holant.ClassicalCatalogRelabel

/-! The physical block code itself supplies the single matrix-identity line
in each sector. The resulting line code retains the physical block tag. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.Code
open Matrix Channel Cook.Directed Pauli.Conditional Pauli.Slot.Hilbert
open scoped Classical Kronecker ComplexOrder MatrixOrder

variable {C D X I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D X} {E : I → Op X} (h : Code S P E) (H : Pauli.Physical S)

def matrixIdentity (i : I) : Op (X × X) := Route.line (pack (E i))

include h H in
omit [DecidableEq I] in
theorem reads_matrixIdentity : Reads S P E (Pauli.Physical.matrices P) (matrixIdentity (E := E)) id := by
  have two : (P.pair (P.pair P)).Allows S (Register.control E (fun i => E i ⊗ₖ E i)) :=
    fiber H h.sectors h.copy h.copy
  have turned := turn_gate H h two
  have eq : (fun i => turn (E i ⊗ₖ E i)) = fun i => Channel.outer (E i) :=
    funext fun i => turn_simple (E i) (h.sectors.adj i)
  rw [eq] at turned
  exact powered H h.sectors (fun i => Matrix.posSemidef_vecMulVec_self_star (pack (E i))) turned 0

include h in
omit [DecidableEq D] [Nonempty D] in
theorem matrixIdentity_injective : Function.Injective (matrixIdentity (E := E)) := by
  intro i j eq
  have hr : pack (E i) ∈ LinearMap.range (Route.line (pack (E j))).mulVecLin := by
    have live := Route.line_fixes (pack (E i))
    rw [show Route.line (pack (E i)) = Route.line (pack (E j)) from eq] at live
    exact ⟨pack (E i),live⟩
  obtain ⟨c,hc⟩ := (Route.line_image _ _).mp hr
  have hE : E i = c • E j := pack.injective (by simpa only [map_smul] using hc)
  by_contra hn
  have hg := congrArg (E i * ·) hE
  rw [h.sectors.idem i,Matrix.mul_smul,h.sectors.orth i j hn,smul_zero] at hg
  exact h.sectors.live i hg

include h in
omit [DecidableEq D] [Nonempty D] [DecidableEq I] in
theorem matrixIdentity_live (i : I) : matrixIdentity (E := E) i ≠ 0 :=
  fun eq => h.sectors.live i (pack.injective (by simpa only [map_zero] using (Route.line_zero _).mp eq))

include h in
def matrixIdentityNames : I ≃ Name (matrixIdentity (E := E)) := by
  let key (i : I) : Name (matrixIdentity (E := E)) := ⟨Set.rangeFactorization _ i,h.matrixIdentity_live i⟩
  refine Equiv.ofBijective key ⟨fun i j eq => h.matrixIdentity_injective (congrArg (named _) eq),?_⟩
  intro j
  obtain ⟨i,hi⟩ := named_exists j
  exact ⟨i,named_injective _ hi⟩

include h H in
theorem matrixIdentity_code : Code S (Pauli.Physical.matrices P) (matrixIdentity (E := E)) := by
  let M := matrixIdentity (E := E)
  have code := copied H h.sectors (M := M) (fun i => Route.line_pos _) (fun i => Route.line_idem _)
    (h.reads_matrixIdentity H)
  exact (show Code S (Pauli.Physical.matrices P) (named M) from ⟨code.sectors,code.equality⟩).rename
    h.matrixIdentityNames

include h H in
omit [DecidableEq I] in
theorem matrixIdentity_reads_physical : Reads S (Pauli.Physical.matrices P) (matrixIdentity (E := E)) P E id := by
  have swapped := (Conditional.swap (Pauli.Physical.matrices P) P).move (h.reads_matrixIdentity H)
  refine Eq.mp (congrArg (((Pauli.Physical.matrices P).pair P).Allows S) ?_) swapped
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Register.control,Matrix.sum_apply,mul_comm]

end Holant.Pauli.Display.Code
